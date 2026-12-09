"""Retokenize the V100 source documents for DeepSeek at matched 256-token lengths."""
import argparse
from bisect import bisect_left
from collections import Counter
import hashlib
import json
from pathlib import Path

import numpy as np
from tokenizers import Tokenizer

from olmoe_requests import documents


REVISION = "521d2bc4fb69a3f3ae565310fcc3b65f97af2580"


def prepare(reference, cache, tokenizer_path, output):
    manifest = json.loads((reference / "requests.json").read_text())
    reference_ids = np.load(reference / "requests.npy")
    old = Tokenizer.from_file(str(cache / "tokenizer.json"))
    new = Tokenizer.from_file(str(tokenizer_path))
    records = [dict(r) for r in manifest["requests"]]
    reserved = {r["group_sha256"] for r in records}
    used = set()
    result = np.empty_like(reference_ids)
    for domain, source in manifest["sources"].items():
        for split in ("history", "holdout"):
            indices = [i for i, r in enumerate(records) if (r["domain"], r["split"]) == (domain, split)]
            partition = records[indices[0]]["source_split"]
            docs = documents(domain, cache / f"{source[2]}-{partition}.parquet")
            by_key = {key: (group, text) for group, key, text in docs}
            rng = np.random.default_rng(35221+indices[0])
            alternatives = iter(rng.permutation(len(docs)))
            for i in indices:
                r = records[i]
                group, text = by_key[r["source_id"]]
                original = old.encode(text, add_special_tokens=False)
                start = r["token_offset"]
                assert original.ids[start:start+256] == reference_ids[i].tolist()
                char = original.offsets[start][0]
                encoded = new.encode(text, add_special_tokens=False)
                matched = len(encoded.ids) >= 256
                r["reference_source_id"] = r["source_id"]
                if not matched:
                    for j in alternatives:
                        group, key, text = docs[j]
                        group_hash = hashlib.sha256((domain+":"+group).encode()).hexdigest()
                        if group_hash in reserved:
                            continue
                        encoded = new.encode(text, add_special_tokens=False)
                        if len(encoded.ids) >= 256:
                            reserved.add(group_hash)
                            r.update(source_id=key, group_sha256=group_hash)
                            break
                    else:
                        raise RuntimeError("No unused eligible replacement document")
                    start = int(rng.integers(len(encoded.ids)-255))
                else:
                    start = min(bisect_left([a for a,_ in encoded.offsets], char), len(encoded.ids)-256)
                result[i] = encoded.ids[start:start+256]
                digest = hashlib.sha256(result[i].astype("<i4").tobytes()).hexdigest()
                assert digest not in used
                used.add(digest)
                r.update(token_offset=start, doc_tokens=len(encoded.ids), sha256=digest,
                         same_source_as_olmoe=matched)
    assert len({r["group_sha256"] for r in records}) == len(records) == 512
    output.mkdir(exist_ok=True, parents=True)
    np.save(output / "requests.npy", result, allow_pickle=False)
    (output / "requests.json").write_text(json.dumps(dict(model_rev=REVISION, sources=manifest["sources"],
        requests=records), indent=2)+"\n")
    print("Matched source documents", Counter(r["same_source_as_olmoe"] for r in records), flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for key in ("reference", "cache", "tokenizer", "output"):
        p.add_argument(key, type=Path)
    a = p.parse_args()
    prepare(a.reference, a.cache, a.tokenizer, a.output)
