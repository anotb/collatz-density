# From finite checks to a period bound

[CycleResult.lean](CycleResult.lean) states the result for the ordinary Collatz map. An odd step sends $x$ to $3x+1$. The division by two that follows counts as a second step.

| Theorem | What it proves |
|:---|:---|
| [`Collatz.halving_bound`](CycleResult.lean#L94) | An upper bound on the ratio of halvings to odd steps |
| [`Collatz.cycle_length`](CycleResult.lean#L110) | At least 11,115,567,857,750,527 ordinary steps |
| [`Collatz.count_coordinates`](CycleResult.lean#L121) | A formula for both counts in terms of two integers $u,v$ with $u\ge1$ and $0\le v<4u$ |
| [`Collatz.first_four`](CycleResult.lean#L142) | Only four lengths can occur below twice the bound |

[CycleCandidates.lean](CycleCandidates.lean) gives the longer list. The theorem [`membership`](CycleCandidates.lean#L67) places every nontrivial positive return through 200 quadrillion ordinary steps in a finite set. [`card`](CycleCandidates.lean#L58) proves that this set has exactly 447 distinct lengths. The [CSV](../lengths.csv) lists them with both step counts.

## The two inputs

1. [`SmallDescent 64`](src/Period.lean#L20) says that every odd $1<x<2^{64}$ eventually falls below $x$. This follows from [Bařina’s verification](https://doi.org/10.1007/s11227-025-07337-0).
2. [`ReturnChecks`](CycleResult.lean#L17-L35) gives the seven finite tests. Each selected start must go below $2^{48}$ within 2,048 shortcut steps. A shortcut combines an odd step and its first halving.

The [job list](../jobs.csv) counts rows from zero within each batch. The Lean tables use the following indices.

| Batch | First table index | End, excluded | Scale |
|:---|---:|---:|:---|
| A | 0 | 431,166,034,846,567 | 47–96 |
| B | 0 | 550,000,006,000,017 | 47–100 |
| C | 6,000,017 | 550,000,006,000,017 | 47–100 |
| D | 6,000,017 | 550,000,005,500,016 | 47–100 |
| E | 5,500,016 | 550,000,005,500,016 | 47–100 |
| F | 0 | 323,918,557,278,749 | 63–103 |
| G | 0 per block | [Four block sizes](src/EightTables.lean#L20-L23) | 63–103 |

Batch A uses the [six ranges](src/FirstBoth.lean) in [`ByTime`](src/DeadlineGrid.lean#L30). B through G use [`LocalPass`](src/LocalSweep.lean#L14) with ten blocks. In G the job list concatenates four tables of 500, 500, 500 and 116 jobs. [Bridge.lean](src/Bridge.lean) gives a second statement using the job schedules and their computation predicates.

## Reading the proof

The [note](../period.pdf) follows the proof in a different order from the imports. [BoundedClock](src/BoundedClock.lean) bounds the score on every later part of an orbit. [BoundedSlope](src/BoundedSlope.lean) compares paths that meet within 120 shortcuts. [LeadSwitch](src/LeadSwitch.lean) changes the comparison while keeping the same incoming path and proves the ratio bound. [CycleBound](../CycleBound.lean) finishes the integer argument using only Lean’s standard library.

## Build

From this directory with [elan](https://github.com/leanprover/elan) installed, run

~~~sh
lake exe cache get
lake build
lake env leanchecker -v CycleResult CycleCandidates
~~~

The build prints the axioms of all six theorems. The last command replays the two final modules against their imports. The finite tests are hypotheses. The build does not repeat the CPU and GPU runs.
