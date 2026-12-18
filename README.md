# How long would a second Collatz cycle have to be?

**At least 11,115,567,857,750,527 ordinary steps**, assuming the two computations below.
An odd step takes $x$ to $3x+1$. Halving the result counts as a second step.
With this convention the familiar cycle $1 \to 4 \to 2 \to 1$ takes three steps.

[Paper](https://github.com/anotb/collatz-density/blob/d104e8cc9b8bd33614faaa736a50347ec5e76ca7/cycles/period.pdf) · [Lean statements](cycles/Challenge.lean) · [Proof](cycles/Solution.lean) · [Computation record](https://github.com/anotb/collatz-density/blob/d104e8cc9b8bd33614faaa736a50347ec5e76ca7/cycles/receipt.json) · [List of lengths](https://github.com/anotb/collatz-density/blob/d104e8cc9b8bd33614faaa736a50347ec5e76ca7/cycles/lengths.csv)

## Why the length is so constrained

Suppose a lap takes $k$ odd steps and $h$ halvings. The factors around the lap multiply to one, so

$$
\frac{h}{k}-\log_2 3
=\frac{1}{k}\sum_{\text{odd inputs }x}\log_2\left(1+\frac{1}{3x}\right).
$$

The right side measures the effect of the extra one in $3x+1$.
[Bařina (2025), §6](https://doi.org/10.1007/s11227-025-07337-0) reported a lower bound of **355,504,839,929 ordinary steps**.
The new calculation limits how the contributions from different steps can occur together.

Consider every positive integer whose path eventually joins the proposed cycle. The smallest of them must be odd, since an even one would immediately halve to a smaller one. By the small-start check it is at least $2^{64}$. This applies even to paths that start outside the cycle.

The proof compares short paths into the same point. It tracks the height after subtracting the main change caused by the odd steps and halvings. A path that gives too large a correction must either admit a further comparison or come from a start on one of the test grids. The latter would fall below $2^{48}$, which is impossible for a path into this cycle. Iterating the comparisons around repeated laps gives the upper bound on $h/k$ in [LeadSwitch](cycles/Proof/LeadSwitch.lean).

## The two computational inputs

1. **Small descent.** Every odd $1<x<2^{64}$ eventually falls below $x$. This follows from Bařina's verification of convergence below $2^{71}$.
2. **Return checks.** Every selected start falls below $2^{48}$ within 2,048 shortcut steps. A shortcut combines an odd step with the halving that follows it. The [seven batches](https://github.com/anotb/collatz-density/blob/d104e8cc9b8bd33614faaa736a50347ec5e76ca7/cycles/jobs.csv) report 39,052,455,425,844 checks. A start may occur more than once.

Lean proves the implication from these inputs. The computations themselves ran outside Lean.
The [companion proof](https://github.com/anotb/collatz-density/tree/d104e8cc9b8bd33614faaa736a50347ec5e76ca7/cycles/proof) fixes the tables used in the runs.
Here `ReturnChecks` permits any tables satisfying the same local inequalities. It requires a witness for each improved rejection threshold and uses one rounded value per row across all scales. Batch A forms the first grid, B–E the second, and F–G the third.

## Which lengths are left?

Write $P=6815479227973696$, $Q=4300088629776831$, $p=766512153894657$ and $q=483615324366283$.
The ratio bound gives $Qh\le Pk$. Following [Eliahou (1993)](https://doi.org/10.1016/0012-365X(93)90052-U), use the fact that $qP-pQ=1$ to write

$$
(k,h)=u(Q,P)+v(q,p),\qquad u\ge 1,\quad 0\le v<4u.
$$

The strict upper bound on $v$ uses $(P+4p)/(Q+4q)<\log_2 3$.
Thus each possible ordinary length has the form $(Q+P)u+(q+p)v$. The restriction holds at any length, including a return after several laps.

| Lean theorem | Conclusion |
|---|---|
| `Collatz.halving_bound` | $Qh \le Pk$ |
| `Collatz.cycle_length` | At least $Q$ odd steps, $P$ halvings and $N=P+Q$ ordinary steps |
| `Collatz.count_coordinates` | The two integer coordinates above exist |
| `Collatz.first_four` | Below $2N$ the only choices are $u=1$ and $v=0,1,2,3$ |
| `Collatz.Candidates.membership` | Through 200,000,000,000,000,000 steps every such length is in the list |
| `Collatz.Candidates.card` | The list contains exactly 447 distinct integers |

The last count is unconditional. Whether any candidate occurs as the length of a nontrivial positive cycle is open.
[Hercher's $m$-cycle theorem](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.html) concerns a separate quantity, the number of local minima.

## Building the proof

With [elan](https://github.com/leanprover/elan) installed, run

```sh
cd cycles
lake exe cache get
lake build Challenge Solution
```

[Comparator](cycles/comparator.json) matches the six statements in `Challenge` to the proofs in `Solution`. The two modules build separately. The proof uses only propositional extensionality, classical choice and quotient soundness.

Rahil Banthia directed the work and maintains the [Apache-2.0](LICENSE) source. OpenAI's GPT developed the argument, wrote the computational and Lean code, and helped prepare the paper. Google's Gemini 4 Neon reviewed the exposition.
