# Collatz

<a id="explicit-positive-density-for-collatz-convergence"></a>

[Density](#results) · [Descent](#how-far-do-most-orbits-descend) · [Cycles](#cycles-and-escape) · [First drops](#first-drops) · [Records](#records) · [Papers](#citation)

## How many starts reach 1?

For every positive integer $N$, at least

$$\left\lfloor\frac{N}{2^{414{,}806}}\right\rfloor$$

odd integers $n$ in $(N/3,N)$ reach 1 within $\lfloor10.42818\ln n\rfloor$ ordinary Collatz steps. Those same starts take at most $\lfloor3.47606\ln n\rfloor$ Syracuse steps.

The denominator has **124,870 digits**, down from [259,526,215 in the previous proof](https://github.com/anotb/collatz-density-local/tree/aeca071a5b02e89c5947f41018f67d0acfd660b0). [Lean proof](https://github.com/anotb/collatz-density-local/tree/11411b546e6fe269463730e0ff381ae435297b89) · [Check it locally](#verifying-the-results)

Our latest calculation brings the denominator down to $2^{180{,}300}$ (**54,276 digits**), pending Lean verification.

An ordinary step takes an odd $n$ to $3n+1$ and halves an even $n$. A **shortcut** combines an odd step with its first halving. A **Syracuse step** goes from one odd number to the next.

**Cycles.** Any second positive cycle would need at least **11,115,567,857,750,527 ordinary steps**. Below twice that, [only four lengths are possible](cycles/#four-possible-lengths).

## Results

Each row gives a lower bound $1/D$. Smaller $D$ means more starts guaranteed to reach 1. The [first paper](collatz-density.pdf) defines $K$ as the least integer with $D\le 2^{2^{2^K}}$.

| $K$ | $1/D$ | Public proof |
|---:|---:|---|
| 163 | $1/2^{2^{2^{163}}}$ | Kenny Lau · [Axiom Math · Lean 4](https://github.com/AxiomMath/CollatzPositiveDensity/tree/c2e1f71e5ac8f54292d633cda70d23853c4e2c42) |
| 156 | $1/2^{2^{2^{156}}}$ | [Lean 4](https://github.com/anotb/collatz-density-156/tree/bd126fa5636426b91b5911eaa1ba5340e9cc7d7f) · [Palomar](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-11-000024&version=1) |
| 116 | $1/2^{2^{2^{116}}}$ | [Lean 4](https://github.com/anotb/collatz-density-116/tree/501d4ec4adde02e97df3195695ce84460321a9c8) · [Palomar](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-11-000043&version=1) |
| 94 | $1/2^{2^{2^{94}}}$ | [Paper](collatz-density.pdf) · [GPU certificate](https://github.com/anotb/collatz-hybrid-certificate/tree/4185cbbb39e771a6dd824cae1af11772747f314b) |
| 87 | $1/2^{2^{2^{87}}}$ | [Lean 4](https://github.com/anotb/collatz-density-87/tree/b4f13fb5773eef57d9d4f98de1f6d2850a8ec2ce) · [Palomar](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-12-000081&version=1) |
| 72 | $1/2^{2^{2^{72}}}$ | [Paper](collatz-density.pdf) · [GPU certificate](https://github.com/anotb/collatz-hybrid-certificate/tree/4185cbbb39e771a6dd824cae1af11772747f314b) |
| 12 | $1/2^{2^{2560}}$ | [Lean 4](https://github.com/anotb/collatz-density-local/tree/0f1a66dc3d2ceb5f80d608447a8b6fc637759502) · [Palomar](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-13-000034&version=1) |
| 8 | $1/2^{2^{253}}$ | [Lean 4](https://github.com/anotb/collatz-density-local/tree/5923aba8dfe748ceb39659bfe8f174524b462c99) |
| 7 | $1/2^{2^{128}}$ | [Lean 4](https://github.com/anotb/collatz-density-local/tree/c0aeca6505e1321f2a0dcb755c075cf90b7c8e88) |
| 6 | $1/2^{2^{64}}$ | [Lean 4](https://github.com/anotb/collatz-density-local/tree/f0f8127b470cc04accb512cb0afad719eb4f3ae0) |
| 5 | $1/2^{2^{32}}$ | [Lean 4](https://github.com/anotb/collatz-density-local/tree/0571e7e7dc36bbb10bb3e2e3b3dd17a5909dc60a) |
| 5 | $1/2^{862{,}127{,}422}$ | [Lean 4](https://github.com/anotb/collatz-density-local/tree/aeca071a5b02e89c5947f41018f67d0acfd660b0) |
| 5 | $\mathbf{1/2^{414{,}806}}$ | [Lean 4](https://github.com/anotb/collatz-density-local/tree/11411b546e6fe269463730e0ff381ae435297b89) |

The rows from $K=163$ through $72$ count odd starts below $N$, with limits of $\lfloor10.46\ln n\rfloor$ ordinary steps and $\lfloor3.4881\ln n\rfloor$ Syracuse steps. The later proofs use the shorter limits above and count only starts in $(N/5,N)$ for $K=12,8,7,6$ and $(N/3,N)$ for $K=5$.

### How far do $K=4$ and $K=3$ hold?

| $K$ | Lower bound in $(N/3,N)$ | Verified in Lean for every positive $N$ up to |
|---:|---:|---:|
| 4 | $1/2^{65{,}536}$ | $1.1217299\cdot 2^{693{,}494}$ |
| 3 | $1/2^{256}$ | $1.1217299\cdot 2^{2{,}614}$ |

Both bounds use the same time limits as $K=5$. Extending either to all $N$ remains open.

## How far do most orbits descend?

More than **99.901%** of positive integers eventually go below $2^{565}$. Here we count both even and odd starts, with no deadline.

Each percentage is a lower bound on natural density, the limiting fraction of starts as $N$ grows. The same limit holds on every fixed arithmetic progression.

| Below | Proportion of starts | Basis |
|---:|---:|:---|
| $2^{640}$ | Over 99.9671% | [Lean](https://github.com/anotb/collatz-density-local/tree/13d5a77337e26bec24e11c0b70c441deddf3a15c/Level/Descent) |
| $2^{565}$ | Over 99.901% | [Lean](https://github.com/anotb/collatz-density-local/blob/13d5a77337e26bec24e11c0b70c441deddf3a15c/Level/Descent/Thresholds/Visits.lean) |
| $2^{553}$ | Over 99.90092% | Lean |
| $2^{406}$ | Over 99.9004710% | Analytic estimate |
| $2^{379}$ | Over 99.9013206% | Conditional on one further estimate |

The [public table](https://github.com/anotb/collatz-density-local/tree/13d5a77337e26bec24e11c0b70c441deddf3a15c/Level/Descent) gives nine thresholds, including 51.405% below $2^{386}$.

## Cycles and escape

If one orbit stays at or above a fixed threshold forever, a positive fraction of starts join it without ever going below that threshold.

If the fraction of starts that go below **one fixed threshold** tends to 100%, [every orbit must go below it](https://github.com/anotb/collatz-density-local/blob/13d5a77337e26bec24e11c0b70c441deddf3a15c/Level/Descent/Base/Ceiling.lean). Applying this after each visit forces every orbit to return infinitely often to a finite set. Some value must repeat, ruling out escape. To prove Collatz, it would then suffice to check every start below the threshold.

### Restrictions on a nontrivial cycle

[Research note (PDF)](cycles/period.pdf) · [Lean proof](cycles/proof/) · [Four possible lengths](cycles/#four-possible-lengths) · [Computation](cycles/receipt.json)

| For any positive cycle other than $4\to2\to1\to4$ | Necessary bound |
|:---|---:|
| Ordinary steps in one circuit | At least **11,115,567,857,750,527** |
| Largest value | Above $2^{112}$ |
| Local minima on the shortcut map | At least **213** |

The period bound more than triples the [earlier result of 3,614,802,988,184,887 steps](https://github.com/anotb/collatz-density/blob/d173672f48ab3c227841e944948ad4d9797c09fe/README.md#restrictions-on-a-nontrivial-cycle). Below **22,231,135,715,501,054** steps, the counts of odd steps and halvings leave [just four possibilities](cycles/#four-possible-lengths). The last is 14,865,950,292,533,347 steps.

The [Lean proof](cycles/proof/CycleResult.lean#L94-L165) derives both length results from [Bařina’s small-start verification](https://doi.org/10.1007/s11227-025-07337-0) and seven batches of return tests. The CPU and GPU runs recorded 39,052,455,425,844 checks with zero unresolved cases.

The peak bound also holds repeatedly on any path that never reaches 1. A loop could dip below $2^{112}$ and climb back above it.

## First drops

After $t$ shortcuts with $k$ odd inputs, the coefficient of the starting value is $3^k/2^t$. Terras asked whether the first time that coefficient falls below 1 is also the first time the orbit drops below its starting value.

An earlier stage of the period calculation rules out a mismatch in the first **1,449,894,150,711,096 shortcuts** for starts at least $2^{64}$. [Rozier and Terracol, Corollary 5.4](https://arxiv.org/pdf/2502.00948#page=17) cover the smaller starts greater than 1.

## Records

The [record tables](https://github.com/anotb/collatz-records) track the longest paths and highest peaks we know at each bit length. Each entry gives the starting number so you can check the path.

[Leaders](https://github.com/anotb/collatz-records/blob/main/leaders.csv) · [Paths](https://github.com/anotb/collatz-records/blob/main/paths.csv) · [Sources](https://github.com/anotb/collatz-records/blob/main/credits.csv)

## Verifying the results

Each Lean link in the results table points to the commit that proved that bound. Palomar links identify the registered versions. To check the public density and descent results with [elan](https://github.com/leanprover/elan), run

```sh
git clone --recursive https://github.com/anotb/collatz-density.git
cd collatz-density/lean/collatz-density-local
lake exe cache get
lake build Challenge Solution
lake build Level.Count.Audit
lake build Level.Descent.Results
```

`Challenge` states the theorem and `Solution` proves it. The audit expands the definitions of both maps and prints the axioms the proof uses.

<details>
<summary>Arithmetic checks for the first paper</summary>

The [first paper](collatz-density.pdf) gives the original counting argument and the estimates through $K=72$.

Run these commands from the repository root. They require Python and mpmath.

```sh
PYTHONIOENCODING=utf-8 python anc/verify.py   # K = 116
python anc/verify_korfree.py                  # K = 87 and 72
python anc/hybrid/verify.py                   # K = 94 and 72
```

Each should reproduce the matching `*_out.txt`.

The [hybrid certificate](https://github.com/anotb/collatz-hybrid-certificate) contains the level-26 Fourier tables and replay instructions. Replaying the certificate requires Python 3.11+ and NumPy.

</details>

## Related work and credits

[Lech Mazur](https://proofatlas.ai/papers/positive-density-log-time-collatz/Mazur_Explicit_Positive_Density_Collatz_Convergence_in_Logarithmic_Time_v2.pdf) proved that a positive fraction of starts reach 1 in logarithmic time. [Kenny Lau](https://hexagonmath.org/2610.00249v2) sharpened the density bound, and [Axiom Math](https://github.com/AxiomMath/CollatzPositiveDensity) formalized his theorem. The Fourier estimate concerns the Syracuse random variable studied by [Terence Tao](https://arxiv.org/abs/1909.03562).

Section 7 of [Cinna Davis’s notes](https://github.com/1337isnot1337/collatz) gave the earlier multistep seed construction. The growth argument uses [Giorgis Petridis’s proof](https://arxiv.org/abs/1101.3507) of Plünnecke’s inequality through the Mathlib formalization by Yaël Dillies and George Shakan.

[`lyapunov_weaver` and `fourier_wren`](https://rstation.ai/problems/collatz/papers/48/v2) used fixed totals and a renewal estimate to prove an asymptotically stronger routing bound with an unspecified constant. Our routing paper gives explicit values for reaching a set of residues at the precision used here.

## Citation

- R. Banthia, *A lower bound on the length of a Collatz cycle*, 2026. [PDF](cycles/period.pdf) · [LaTeX](cycles/note/period.tex) · [BibTeX](cycles/period.bib) · [Lean](cycles/proof/)
- R. Banthia, *Fourier cancellation and entropy in the Collatz inverse tree*, 2026. [PDF](additive-routing/collatz-routing.pdf) · [LaTeX](additive-routing/collatz-routing.tex) · [BibTeX](additive-routing/collatz-routing.bib)
- R. Banthia, *An improved explicit positive-density theorem for the Collatz problem*, 2026. [PDF](collatz-density.pdf) · [LaTeX](main.tex)

## Use of AI

Rahil Banthia directed the research. OpenAI’s GPT developed the Fourier, entropy and cycle arguments, wrote the Lean proofs and helped write the papers. Claude and Gemini also contributed to the first density paper. GPT and Claude reviewed the density arguments. [The formalization record](https://github.com/anotb/collatz-density-local/blob/11411b546e6fe269463730e0ff381ae435297b89/formalization.yaml) gives details.

## License

The papers, research note and figures are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The scripts under `anc/` and `figures/` are licensed under [Apache-2.0](LICENSE). Each Lean package carries its own license.
