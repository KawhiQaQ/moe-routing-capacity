"""Prepare disjoint 256-token prefill requests from three pinned public corpora."""
import argparse
import hashlib
import json
import shutil
from pathlib import Path
from urllib.request import urlopen

import numpy as np
import pyarrow.parquet as pq
from tokenizers import Tokenizer


MODEL_REV = "6d84c48581ece794365f2b8e9cfb043c68ade9c5"
SOURCES = {
    "text": ("Salesforce/wikitext", "b08601e04326c79dfdd32d625aee71d232d685c3", "wikitext-2-raw-v1", "train"),
    "math": ("openai/gsm8k", "740312add88f781978c0658806c59bc2815b9866", "main", "train"),
    "code": ("code-search-net/code_search_net", "bd0cf261e357a3eb5c8fba490d23ec1a1cd59555", "python", "validation"),
}


def documents(domain, path):
    rows = pq.read_table(path).to_pylist()
    if domain == "text":
        articles = {}
        title = None
        for row in rows:
            line = row["text"].strip()
            if line.startswith("= ") and not line.startswith("= =") and line.endswith(" ="):
                title = line[2:-2].strip()
                articles.setdefault(title, [])
            if title and line:
                articles[title].append(line)
        return [(key, key, "\n".join(lines)) for key, lines in articles.items()]
    if domain == "math":
        return [(r["question"], str(i), r["question"] + "\n" + r["answer"]) for i, r in enumerate(rows)]
    return [(r["repository_name"], r["func_code_url"], r["func_code_string"]) for r in rows]


def fetch(url, path):
    if not path.exists():
        tmp = path.with_suffix(".part")
        with urlopen(url, timeout=120) as src, tmp.open("wb") as dst:
            shutil.copyfileobj(src, dst)
        tmp.replace(path)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("cache", type=Path)
    p.add_argument("output", type=Path)
    args = p.parse_args()
    args.cache.mkdir(parents=True, exist_ok=True)
    args.output.mkdir(parents=True, exist_ok=True)
    tokfile = args.cache / "tokenizer.json"
    fetch(f"https://huggingface.co/allenai/OLMoE-1B-7B-0924/resolve/{MODEL_REV}/tokenizer.json", tokfile)
    tokenizer = Tokenizer.from_file(str(tokfile))
    rng = np.random.default_rng(91403)
    ids, manifest, used_groups, used_content = [], [], set(), set()
    for split, windows in (("history", 192), ("holdout", 64)):
        domains = np.resize(list(SOURCES), windows * 2)
        rng.shuffle(domains)
        selected = {}
        for domain, (repo, rev, subset, prior_split) in SOURCES.items():
            partition = prior_split if split == "history" else "test"
            path = args.cache / f"{subset}-{partition}.parquet"
            fetch(f"https://huggingface.co/datasets/{repo}/resolve/{rev}/{subset}/{partition}-00000-of-00001.parquet", path)
            candidates = documents(domain, path)
            selected[domain] = []
            for j in rng.permutation(len(candidates)):
                group, key, text = candidates[j]
                g = hashlib.sha256((domain + ":" + group).encode()).hexdigest()
                if g in used_groups:
                    continue
                tokens = tokenizer.encode(text, add_special_tokens=False).ids
                if len(tokens) < 256:
                    continue
                start = int(rng.integers(len(tokens) - 255))
                sample = np.asarray(tokens[start:start+256], dtype="<i4")
                digest = hashlib.sha256(sample.tobytes()).hexdigest()
                if digest in used_content:
                    continue
                used_groups.add(g)
                used_content.add(digest)
                record = dict(domain=domain, split=split, source_split=partition, source_id=key,
                              group_sha256=g, token_offset=start, doc_tokens=len(tokens), sha256=digest)
                selected[domain].append((record, sample))
                if len(selected[domain]) == int(np.count_nonzero(domains == domain)):
                    break
            if len(selected[domain]) < np.count_nonzero(domains == domain):
                raise RuntimeError(f"Insufficient eligible {domain} documents for {split}")
        for domain in domains:
            record, sample = selected[domain].pop()
            manifest.append(record)
            ids.append(sample)
    np.save(args.output / "requests.npy", np.stack(ids), allow_pickle=False)
    (args.output / "requests.json").write_text(json.dumps(dict(model_rev=MODEL_REV, sources=SOURCES,
                                                  requests=manifest), indent=2) + "\n")


if __name__ == "__main__":
    main()
