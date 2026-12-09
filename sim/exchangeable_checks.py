"""Integer arithmetic oracle for correlated exchangeable candidate sets."""
from itertools import combinations
from math import comb, lcm
import numpy as np
from run_cpu import SEED, write


def placements(total, h):
    for separators in combinations(range(1, total), h-1):
        yield np.diff((0, *separators, total))


def cases():
    rng = np.random.default_rng(SEED + 47)
    for h in range(3, 8):
        labels = range(h)
        masks = np.array([[(s >> i) & 1 for i in labels] for s in range(1 << h)])
        common = lcm(*(comb(h, d) for d in range(1, h+1)))
        for extra in [1, h//2+1, h]:
            total = h + extra
            m, u = divmod(total, h)
            cut_sizes = np.array(list(placements(total, h))) @ masks.T
            for rep in range(12):
                weights = rng.integers(1, 10, size=h)
                if rep == 0:
                    weights[1:] = 0
                elif rep == 1:
                    weights[:-1] = 0
                denom = common * weights.sum()
                demand = np.zeros(1 << h, dtype=np.int64)
                for d, weight in enumerate(weights, 1):
                    for subset in combinations(labels, d):
                        mask = sum(1 << i for i in subset)
                        inside = (np.arange(1 << h) & mask) == mask
                        demand += int(weight) * (common // comb(h,d)) * inside
                light = demand[(1 << (h-u))-1]
                assert demand[-1] == denom
                for numerator in [7, 10, 13]:
                    # Lane capacity = numerator/(10*h); use the product denominator.
                    losses = (10*h*demand[None,:] - numerator*denom*cut_sizes).max(axis=1)
                    expected = max(0, 10*h*light-numerator*denom*m*(h-u),
                                   10*h*denom-numerator*denom*total)
                    assert losses.min() == expected
                    yield h, total, rep, numerator, len(cut_sizes), 1 << h, expected, 10*h*denom


if __name__ == "__main__":
    write("exchangeable_integer", "h total rep capacity_numerator allocations subsets loss_numerator loss_denominator", cases())
