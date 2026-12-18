# A lower bound on the length of a Collatz cycle

Rahil Banthia · 17 December 2026

[Research note (PDF)](period.pdf) · [447 lengths (CSV)](lengths.csv) · [Lean proof](proof/) · [Computation](receipt.json) · [BibTeX](period.bib)

The familiar loop 1 → 4 → 2 → 1 takes three steps. Any other positive Collatz cycle would take at least **11,115,567,857,750,527 ordinary steps** to go around once. An odd step and the halving that follows count separately.

[David Bařina reported a lower bound of 355,504,839,929 steps in 2025](https://link.springer.com/article/10.1007/s11227-025-07337-0). Our first two calculations raised it to 2.30 trillion and then 29.91 trillion. Comparing short paths into the same point took the bound past a quadrillion. [Table 1](period.pdf#page=3) gives each increase.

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

## Through 200 quadrillion steps

We chose 200 quadrillion as the cutoff for the list. The first batch left 13,443 lengths in this range. The next six ruled out 12,996 of them, leaving **447 candidate lengths**. The rule also applies beyond the cutoff.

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
