# A lower bound on the length of a Collatz cycle

Rahil Banthia · 17 December 2026

Any positive cycle other than $1\to4\to2\to1$ would take at least **11,115,567,857,750,527 ordinary steps** to go around once. The [previous bound here](https://github.com/anotb/collatz-density/blob/d173672f48ab3c227841e944948ad4d9797c09fe/README.md#restrictions-on-a-nontrivial-cycle) was 3,614,802,988,184,887.

| Operation | Minimum count |
|:---|---:|
| $x\mapsto 3x+1$ for odd $x$ | 4,300,088,629,776,831 |
| $x\mapsto x/2$ for even $x$ | 6,815,479,227,973,696 |

The bound applies regardless of the smallest or largest number in the cycle.

## Where the number comes from

Write $k$ for the number of odd steps and $h$ for the number of halvings. The computation gives the upper bound below. The lower bound follows from the $+1$ in every odd step. To get back to the start we need $3^k<2^h$.

$$
\frac{766512153894657}{483615324366283}
< \frac{h}{k} \le
\frac{6815479227973696}{4300088629776831}.
$$

The cross products differ by exactly one. No fraction in this interval can have a smaller denominator than the one on the right. Its numerator is also the smallest possible. Adding them gives the period bound.

## What you can check

The upper bound uses descent for odd starts $1<x<2^{64}$, covered by [David Bařina’s verification](https://doi.org/10.1007/s11227-025-07337-0), and seven batches of finite checks. Across 4,595 GPU and CPU jobs, all 39,052,455,425,844 return checks cleared. A start can occur in more than one check.

[CycleBound.lean](CycleBound.lean) proves the period bound from the upper inequality, including the comparison of powers on the left. [check.py](check.py) verifies the [job list](jobs.csv) against the [receipt](receipt.json). From this directory, with Python 3 and Lean installed through elan, run

~~~sh
python check.py
lean +leanprover/lean4:v4.35.0-rc2 CycleBound.lean
~~~

Each job covers a half-open range of rows within its batch. The checker verifies that each batch has no gaps or overlaps, that all receipt hashes are distinct and that the counts agree.

The full Lean deduction of the upper inequality from the scan conditions passed local kernel replay. The receipt records hashes of that proof and the original reports. Reproducing that step and the device runs requires the private proof and scan files.
