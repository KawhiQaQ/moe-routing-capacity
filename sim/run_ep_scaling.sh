#!/usr/bin/env bash
# Serial, order-balanced strong scaling on one four-3090 node.
set -euo pipefail
plans=${1:?path to the original routing plans}
output=${2:?path to a new or resumable result directory}
here=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$output"
export CUDA_DEVICE_ORDER=PCI_BUS_ID OMP_NUM_THREADS=1
mapfile -t ids < <(nvidia-smi --query-gpu=uuid --format=csv,noheader)
test "${#ids[@]}" -eq 4
{
    date -Is
    nvidia-smi --query-gpu=index,uuid,pci.bus_id,name,memory.total,driver_version,power.limit --format=csv
    nvidia-smi topo -m
    nvidia-smi topo -p2p r
    python -c 'import torch; print(torch.__version__,torch.version.cuda,torch.cuda.nccl.version())'
    sha256sum "$plans"/*.npz "$here/ep_trace_bench.py" "$0"
} > "$output/environment.txt"
labels=(single0 pair01 pair02)
devices=("${ids[0]}" "${ids[0]},${ids[1]}" "${ids[0]},${ids[2]}")
ranks=(1 2 2)
job() {
    local id=$1 model=$2 size=$3 dest=$4
    shift 4
    CUDA_VISIBLE_DEVICES="${devices[id]}" torchrun --standalone --nproc-per-node="${ranks[id]}" \
        "$here/ep_trace_bench.py" "$plans/$model-b$size.npz" "$output/${labels[id]}/$dest" "$@"
}
for id in 0 1 2; do
    for model in olmoe64 deepseek64; do
        job "$id" "$model" 512 "smoke-$model" --layers 1 --windows 1 --repeats 1 --warmup 1
    done
done
block=0
for size in 512 4096 1024 2048; do
    for model in olmoe64 deepseek64; do
        for offset in 0 1 2; do
            id=$(( (block+offset)%3 ))
            job "$id" "$model" "$size" "$model-b$size"
        done
        block=$((block+1))
    done
done
