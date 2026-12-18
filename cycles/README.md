# A lower bound on the length of a Collatz cycle

Rahil Banthia · 17 December 2026

[Research note (PDF)](period.pdf) · [447 lengths (CSV)](lengths.csv) · [Lean proof](proof/) · [Computation](receipt.json) · [BibTeX](period.bib)

A positive Collatz cycle other than 1 → 4 → 2 → 1 would take at least **11,115,567,857,750,527 ordinary steps** to go around once. An odd step and the halving that follows count as two.

## Which lengths can a cycle have?

At an odd number $x$, the step $3x+1$ multiplies it by $3+1/x$. Every halving divides it by two. Around a cycle those multipliers have to cancel exactly. The larger the odd numbers, the less each extra $+1$ contributes. Comparing paths into the cycle gives a tight upper bound on their average contribution.

The [rule for any length](period.pdf#page=2) leaves **447 candidate lengths through 200 quadrillion ordinary steps**. The first batch left 13,443. The next six ruled out 12,996 of those. We chose 200 quadrillion as the cutoff for the list. The rule also applies beyond it.

![The 447 candidate lengths through 200 quadrillion ordinary steps. Each dot marks one length.](note/candidates.png)

[Appendix](period.pdf#page=9) · [Exact step counts](lengths.csv) · [Lean proofs of inclusion and count](proof/CycleCandidates.lean)

<a id="four-possible-lengths"></a>

## Four lengths below twice the minimum

Below **22,231,135,715,501,054** steps, only four lengths survive the calculation. Each fixes the number of odd steps and halvings exactly.

| Ordinary steps | Odd steps | Halvings |
|---:|---:|---:|
| **11,115,567,857,750,527** | 4,300,088,629,776,831 | 6,815,479,227,973,696 |
| **12,365,695,336,011,467** | 4,783,703,954,143,114 | 7,581,991,381,868,353 |
| **13,615,822,814,272,407** | 5,267,319,278,509,397 | 8,348,503,535,763,010 |
| **14,865,950,292,533,347** | 5,750,934,602,875,680 | 9,115,015,689,657,667 |

![Four possible periods, followed by a gap of more than 7.36 quadrillion steps. The labels are rounded.](note/periods.png)

Whether a cycle exists at any of these lengths is open. The [Lean theorem](proof/CycleResult.lean#L142-L165) applies however high a cycle climbs.

## How the calculation works

Suppose two paths meet. From then on they visit the same numbers. We use the shorter paths into a hypothetical cycle to constrain the balance between odd steps and halvings all the way around it. [Figure 2 in the note](period.pdf#page=6) shows where the paths can meet.

Write $k$ for the number of odd steps and $h$ for the number of halvings. Let $Q$ and $P$ be the odd count and halving count in the first row. The [main step in Lean](proof/CycleResult.lean#L94-L107) proves

$$
\frac{h}{k} \le \frac{P}{Q}.
$$

It uses two inputs.

- [Bařina verified convergence below $2^{71}$](https://doi.org/10.1007/s11227-025-07337-0). Here we need only that every odd integer $1\lt x\lt 2^{64}$ eventually falls below its starting value.
- [Seven batches of tests](proof/CycleResult.lean#L17-L35) ask whether selected starts go below $2^{48}$ within 2,048 shortcut steps. A shortcut combines an odd step and its first halving. The 4,595 CPU and GPU jobs recorded **39,052,455,425,844 checks** with zero unresolved cases. A start can occur in several checks.

Lean proves the implication from those inputs. The trajectory checks ran separately.

## Calculating the lengths

One lap sends $x$ to $(3^k x+c)/2^h$. The $+1$ terms make $c$ positive, so returning to $x$ requires $3^k\lt 2^h$. Taking $p=766512153894657$ and $q=483615324366283$ gives

$$
\frac{p}{q} \lt \log_2 3 \lt \frac{h}{k} \le \frac{P}{Q}.
$$

The cross products differ by one, $qP-pQ=1$. Put $u=qh-pk$ and $v=Pk-Qh$. These are integers with $u\ge 1$ and $v\ge 0$. Expanding gives

$$
k=Qu+qv,\qquad h=Pu+pv.
$$

The period is $(P+Q)u+(p+q)v$. Its minimum is $P+Q$. Below twice that, $u$ must be 1. Each increase of $v$ adds exactly **1,250,127,478,260,940** steps. At $v=4$ the ratio $(P+4p)/(Q+4q)$ falls below $\log_2 3$ and keeps decreasing. That leaves $v=0,1,2,3$.

## Checking the result

The [proof guide](proof/) gives the Lean build instructions. For a quick check of the arithmetic and the [job list](jobs.csv), run

~~~sh
python cycles/check.py
~~~

The script checks each entry in the CSV. It uses exact fractions because the endpoints look identical in double precision. It checks the job ranges, totals and hashes against the [receipt](receipt.json). It does not rerun the trajectories. [CycleBound.lean](CycleBound.lean) gives a short, standalone proof of the lower bound once the ratio inequality is known.

## Earlier bounds

[Bařina, §6](https://link.springer.com/article/10.1007/s11227-025-07337-0) reported **355,504,839,929** ordinary steps in 2025. Our first two calculations raised that to **2,302,268,119,908** and then **29,912,458,879,543**. Comparing short paths into the same point took the bound past a quadrillion.

[Table 1 in the note](period.pdf#page=3) traces the rest of the calculation, including the [earlier result of 3,614,802,988,184,887 steps](https://github.com/anotb/collatz-density/blob/d173672f48ab3c227841e944948ad4d9797c09fe/README.md#restrictions-on-a-nontrivial-cycle). Each of the last eight increases was exactly the distance between two consecutive lengths in the four-row table above.
