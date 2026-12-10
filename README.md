# Capacity Thresholds and Replica Allocation for Correlated Mixture-of-Experts Routing

A mixture-of-experts layer can turn away expert calls while replicas sit idle. A copy adds slots inside an overloaded group, while a backup outside it lets some of the confined calls leave. We prove that the subset with the most confined demand per copy determines the minimum peak as a fraction of all calls, a bound that online shortest-queue routing attains in the large-batch limit with a fixed total number of copies. Even equally popular experts can require backups. If copies cannot be divided evenly among them, full utilization is possible exactly when an independent uniform backup is available with probability at least the reciprocal of the mean copy count. A shared Gaussian batch context gives an intermediate capacity range in which nearly every batch loses calls, yet those calls account for a vanishing fraction of demand. For heterogeneous lognormal demand, the continuous placement that minimizes expected overflow gives experts with extra copies a common service quantile. The quantile rises with the budget, so a burstier expert can overtake a steadier one. Pairing historical marginal placement with a second choice for the final slot reduces overflow by 26–92% on held-out OLMoE and DeepSeekMoE routes relative to mean-load splitting with native routing. With placement fixed, the second choice raises next-token loss when all calls fit, whereas a capacity factor of 1.25 yields reductions of 0.0357 and 0.0111 nats per token, respectively. The combined policy shifts expert-layer P99 by −0.146 to +0.222 ms in a separate four-GPU PCIe replay.

[Manuscript](manuscript/manuscript.pdf) · [Supplementary material](manuscript/supplement.pdf)

To check the formal proofs, install the Lean toolchain specified in [lean/lean-toolchain](lean/lean-toolchain), then run:

```sh
(cd lean && lake exe cache get)
python3 lean/audit.py --replay
```

For a CPU check of integer placement, run `python3 sim/exchangeable_checks.py` with NumPy, SciPy, and a C++17 compiler. The results are written to `data/exchangeable_integer.csv`.

The [MIT License](LICENSE) covers the code. Copyright in the manuscript and supplementary material is reserved by the authors.
