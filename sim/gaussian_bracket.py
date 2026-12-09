"""Compare a finite-E product-CDF certificate with independent argmax quadrature."""
import numpy as np
from scipy.special import log_ndtr
from run_cpu import SEED, gaussian_prob, write


def brackets():
    rng = np.random.default_rng(SEED + 40)
    for e in [64, 256, 1024, 4096]:
        for rep in range(12):
            env = np.sort(rng.normal(size=e))[::-1]
            for rho in [.09, .25, .49]:
                sd = np.sqrt(1 - rho)
                means = np.sqrt(rho) * env
                grid = means.max() + sd * np.linspace(-8, 10, 289)
                logcdf = np.vstack([log_ndtr((grid - mean) / sd) for mean in means])
                masses = gaussian_prob(env, rho)
                for k in sorted({1, int(e**.25), int(np.sqrt(e))}):
                    inside = logcdf[:k].sum(axis=0)
                    outside = logcdf[k:].sum(axis=0)
                    all_below = np.exp(inside + outside)
                    some_above = -np.expm1(inside)
                    lower = np.exp(outside) * some_above
                    upper = some_above + all_below
                    low, high = lower.argmax(), upper.argmin()
                    truth = masses[:k].sum()
                    assert lower[low] - 1e-8 <= truth <= upper[high] + 1e-8
                    yield e, rep, rho, k, grid[low], grid[high], lower[low], truth, upper[high]


if __name__ == "__main__":
    write("gaussian_bracket", "E rep rho k high_threshold low_threshold lower quadrature upper", brackets())
