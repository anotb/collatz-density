# A lower bound on the length of a Collatz cycle

Rahil Banthia · 17 December 2026

[Research note (PDF)](period.pdf) · [447 lengths (CSV)](lengths.csv) · [Lean proof](proof/) · [Computation](receipt.json) · [BibTeX](period.bib)

The familiar loop 1 → 4 → 2 → 1 takes three steps. Any other positive Collatz cycle would take at least **11,115,567,857,750,527 ordinary steps** to go around once. An odd step and the halving that follows count separately.

[David Bařina’s 2025 paper](https://link.springer.com/article/10.1007/s11227-025-07337-0) put the minimum at 355,504,839,929 steps. Our first two tests brought it to 29.91 trillion. Comparing paths that meet let us [raise the minimum to 11.12 quadrillion steps](#how-the-bound-grew), about **31,267 times** Bařina’s bound.

## What the +1 does

At an odd number $x$, the step $3x+1$ multiplies it by $3+1/x$. A halving divides it by two. To return to the starting number, all those multipliers have to cancel exactly. If one circuit has $k$ odd steps and $h$ halvings, then

$$
\frac{2^h}{3^k}=\prod_{\text{odd steps at }x}\left(1+\frac{1}{3x}\right).
$$

For 1 → 4 → 2 → 1, there is one odd step and there are two halvings. Both sides equal $4/3$. In a second cycle every number would be enormous, so each extra $+1$ would contribute very little. The question is how much they can contribute together.

## How the calculation works

Two paths that meet have the same future. A start that reaches 1 can never feed a second cycle. By comparing paths into the same point, we show that a cycle with too many halvings per odd step would have to meet one of a finite list of paths. [Figure 2](period.pdf#page=6) shows how the comparison works.

- [Bařina verified convergence below $2^{71}$](https://doi.org/10.1007/s11227-025-07337-0). The proof uses only that every odd $1\lt x\lt 2^{64}$ eventually falls below its starting value.
- In [seven batches](proof/CycleResult.lean#L17-L35), each selected trajectory went below $2^{48}$ within 2,048 shortcut steps. A shortcut combines an odd step with its first halving. The 4,595 CPU and GPU jobs recorded **39,052,455,425,844 checks** with zero unresolved cases. A start can occur in several checks.

[Lean proves the upper bound on $h/k$](proof/CycleResult.lean#L94-L107) from those inputs. The trajectory checks ran separately.

## Calculating the lengths

The product above is greater than 1, so $h/k$ must exceed $\log_2 3$. Combining this with the upper bound gives a tiny interval.

$$
\frac{p}{q} \lt \log_2 3 \lt \frac{h}{k} \le \frac{P}{Q}
$$

| Endpoint | Numerator | Denominator |
|:---|---:|---:|
| Lower | $p=$ 766,512,153,894,657 | $q=$ 483,615,324,366,283 |
| Upper | $P=$ 6,815,479,227,973,696 | $Q=$ 4,300,088,629,776,831 |

The cross products differ by one, $qP-pQ=1$. Put $u=qh-pk$ and $v=Pk-Qh$. These are integers with $u\ge 1$ and $v\ge 0$. Expanding gives

$$
k=Qu+qv,\qquad h=Pu+pv.
$$

So every possible length has the form $Nu+Sv$, where $N=P+Q$ is the minimum and $S=p+q$ is **1,250,127,478,260,940** steps. Start a row at each multiple of $N$ and add $S$ until the ratio falls below $\log_2 3$ or the length exceeds the chosen cutoff.

## How the bound grew

The first two tests looked for integers just below powers of two with fractional exponents. In batch A we also looked back up to 16 shortcut steps to find other paths into the same point. That brought the minimum above one quadrillion.

Each of the next eight increases added exactly **1,250,127,478,260,940 steps**. Each time, the numerator of the upper bound on $h/k$ increased by $p$ and its denominator by $q$. Their sum increased by $S=p+q$.

| Calculation | Minimum ordinary steps | Lengths left |
|:---|---:|---:|
| Bařina (2025) | 355,504,839,929 | |
| First crossing test | 2,302,268,119,908 | |
| Second crossing test | 29,912,458,879,543 | |
| Short incoming paths (A) | 1,114,548,031,663,007 | 13,443 |
| Through B | 2,364,675,509,923,947 | 5,807 |
| Through C | 3,614,802,988,184,887 | 3,452 |
| Through D | 4,864,930,466,445,827 | 2,309 |
| Through E | 6,115,057,944,706,767 | 1,633 |
| F and the first 195 jobs of G | 7,365,185,422,967,707 | 1,185 |
| F and the first 669 jobs of G | 8,615,312,901,228,647 | 869 |
| F and the first 1,142 jobs of G | 9,865,440,379,489,587 | 632 |
| **All seven batches** | **11,115,567,857,750,527** | **447** |

The last column counts possible lengths up to 200 quadrillion steps. It starts at batch A, where the counting rule first applies. Each row includes the preceding batches.

## Through 200 quadrillion steps

The last six batches ruled out 12,996 of the 13,443 lengths left after batch A. Each dot below marks one of the **447 remaining candidates**. We stopped the list at 200 quadrillion steps. The same rule works for longer cycles.

![Each dot is an ordinary step count. The rows start at multiples of the minimum length N.](note/candidates.png)

[All 447 lengths in the appendix](period.pdf#page=9) · [Exact step counts (CSV)](lengths.csv) · [Lean proofs of inclusion and count](proof/CycleCandidates.lean)

<a id="four-possible-lengths"></a>

## Four lengths below twice the minimum

Strictly below **22,231,135,715,501,054 ordinary steps**, only the first row of the chart can contribute. Here $u=1$ and $v$ can be 0, 1, 2 or 3.

| Ordinary steps | Odd steps | Halvings |
|---:|---:|---:|
| **11,115,567,857,750,527** | 4,300,088,629,776,831 | 6,815,479,227,973,696 |
| **12,365,695,336,011,467** | 4,783,703,954,143,114 | 7,581,991,381,868,353 |
| **13,615,822,814,272,407** | 5,267,319,278,509,397 | 8,348,503,535,763,010 |
| **14,865,950,292,533,347** | 5,750,934,602,875,680 | 9,115,015,689,657,667 |

![Four possible periods, followed by a gap of more than 7.36 quadrillion steps. The labels are rounded.](note/periods.png)

The next length the rule allows is $2N$ itself. [Lean proves the four-length restriction](proof/CycleResult.lean#L142-L165). Whether any of these lengths occurs is open.

## Checking the result

The [proof guide](proof/) gives the Lean build instructions. For a quick check from the repository root, run

~~~sh
python cycles/check.py
~~~

The script checks all 447 entries using exact fractions. It also checks the [job list](jobs.csv) against the [receipt](receipt.json) for gaps, overlaps and mismatched totals. It does not rerun the trajectories. [CycleBound.lean](CycleBound.lean) gives a standalone proof of the lower bound once the ratio inequality is known.
