#!/usr/bin/env bash
# Run on a four-GPU Linux node. Both arguments are directories on that node.
set -euo pipefail
plans=${1:?pass the frozen plan directory}
output=${2:?pass the GPU result directory}
here=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$output"
export OMP_NUM_THREADS=1
{
    date -Is
    nvidia-smi -L
    nvidia-smi topo -m
    nvidia-smi --query-gpu=index,name,uuid,memory.total,driver_version,power.limit --format=csv
    python -c 'import torch; print("torch, CUDA, NCCL:",torch.__version__,torch.version.cuda,torch.cuda.nccl.version()); assert torch.cuda.device_count()==4 and torch.cuda.is_bf16_supported()'
    sha256sum "$plans"/*.npz "$here/ep_trace_bench.py" "$here/ep_trace_summary.py"
} > "$output/environment.txt"
for model in olmoe64 deepseek64; do
    torchrun --standalone --nproc-per-node=4 "$here/ep_trace_bench.py" "$plans/$model-b512.npz" "$output/smoke-$model" --layers 1 --windows 1 --repeats 1 --warmup 1
done
for b in 512 4096 1024 2048; do
    for model in olmoe64 deepseek64; do
        torchrun --standalone --nproc-per-node=4 "$here/ep_trace_bench.py" "$plans/$model-b$b.npz" "$output/$model-b$b"
    done
done
python "$here/ep_trace_summary.py" "$output"
