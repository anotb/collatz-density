# A 130-bit improvement to the density bound

The proposed lower bound is $\lfloor N/2^{414676}\rfloor$ odd starts in
$(N/3,N)$ with the same deadlines of $\lfloor10.42818\ln n\rfloor$ ordinary
and $\lfloor3.47606\ln n\rfloor$ Syracuse steps. A larger root weight lets
us shorten the route by 132 steps while giving up two bits in the lower
bound on the number of routed leaves.

This is a computer-assisted argument. The new steps below have not been
formalized in Lean. All lemma references are relative to
[Level/Count](https://github.com/anotb/collatz-density-local/tree/13d5a77337e26bec24e11c0b70c441deddf3a15c/Level/Count).
From the repository root, with Python 3 and NumPy installed, run

    git submodule update --init lean/collatz-density-local
    python anc/gain130/verify_gain.py

The last line should read **P = 414676 gain = 130**. The checker reads the
packed data directly, without running Lean. Floating point is used to
propose fractions. The acceptance tests use integers.

## A finite improvement near the root

Write $X=3^{11315}$, $g=1127/1250$, $Q=2^{28}$ and $H=2^{27}-1$.
Take the particular table $u$ given by applying value to 6561, 6561 and
packedValues in Tree/TreeNewProof.checked_table with the inputs from
Tree/TreeNewCertificate. Put $v=\mathrm{lifted}(u)$. By Table.below,
Table.top and Table.expand in Tree/TreeNewLift, $u\le v\le H$ and all
armRow inequalities hold. For $x=3i+2$, the original unnormalized weight
$v(i)(5/x)^g$ satisfies the step condition of Tree/TreeCut.Capacity by
Tree/TreeNewGrowth.RowTable.cap and homogeneity.

Start at $i=1$ and stop expanding an occurrence when $i\ge3^{16}$.
Set $W(i)=u(i)$ there. At each internal occurrence compute

$$
A=76917044 W(4i+2),\qquad
W(i)=\max\{u(i),\lfloor\min(220A,A+B)/Q\rfloor\}.
$$

For $i=3h+1$ take $B=0$. Otherwise use

$$
b=\begin{cases}
207107160 W(4h) & i=3h,\\
386904479 W(2h+1) & i=3h+2,
\end{cases}
\qquad B=b+\left\lfloor1127\lfloor b/(2x)\rfloor/1250\right\rfloor .
$$

The second arms in Tree/TreePath.Second are respectively $y=(4x-2)/3$
and $y=(2x-1)/3$. Both satisfy $y=(fx/3)(1-1/(2x))$ for the corresponding
$f=4,2$. By the coefficient bounds in RowTable.expand and
$(1-z)^{-g}\ge1+gz$ for $0\le z<1$, we have
$B/Q\le W(\lfloor y/3\rfloor)(x/y)^g$. Also $A/Q\le W(4i+2)4^{-g}$.

At each node take the maximum of the original weight and all its computed
values $W(i)(5/x)^g$. If the original weight wins, its step inequality
still holds because child weights only increased. Otherwise the winning
weight $m$ and the new child weights $a,c$ satisfy $m\le220a$ and
$m\le a+c$. If $m\le a$, use the main arm alone. Otherwise take $q=a/m$,
so $1/220\le q<1$ and $m(1-q)\le c$. With no second arm we always have
$m\le a$. This also handles repeated occurrences of a node.

[The traversal](root_gain.py) terminates after 236 expansions of the
frontier, with 39,920,356 occurrences including the last level. It gives
$W(1)=4758227$. Child weights are checked against $2^{28}$ before each
update, so even $220\cdot76917044\cdot2^{28}<2^{63}$. The correction in
$B$ uses quotient and remainder to keep products in range.

Divide all weights by 4758227. The root has weight at least one.
At $4x\ge X$ the unnormalized weights were unchanged, so the crossing
bound is $B_*=(H/4758227)(20/X)^g\le28.21\cdot14.9/X^g$.
Apply Main/FinishGain.cut with this Capacity. For $U=2^{16156}$ the
separated set of leaves of digit two has size at least

$$
\frac{254}{256 B_*}\ge
\frac{254\cdot1.112\cdot8192}{256\cdot28.21\cdot14.9}U\ge21.5U .
$$

Here $X^g\ge1.112\cdot2^{16169}$ follows from
$3^{1000000}>2^{1584962}$ and $1.112^{1000}\le2^{154}$.

## Shorter terminal sweeps

Keep the set $F$ and Offers from Main/FinishGain.count. Start with
Optimized.mixed398 at $R=2402$, $C=313304$, $x=26083328$.
Each row applies Forecast/BudgetBound.sweep_step with sweepLaw and
long_polygon. The columns give $n=2400+R$, the block parameters, cumulative
cost $C$ and the Deficit exponent $x$ in units of $1/65536$ bit.

| n | b | p | T | C | x |
|---:|---:|---:|---:|---:|---:|
|5296|38|8|10567|323871|30988794|
|5868|44|7|11185|335056|37052605|
|6518|50|7|12200|347256|44512402|
|7259|57|6|13104|360360|53653234|
|8091|64|6|14433|374793|64839330|
|9027|72|5|15657|390450|78457552|
|10093|82|5|17315|407765|95309774|
|11315|94|4|18995|426760|116120845|

For each $i=p,\ldots,0$ choose the smallest $D\ge183$ satisfying the
precision inequality of OptionOK. For each proposed $s,t$ the
[checker](verify_gain.py) replays Forecast/BudgetReplay.cubeCheck with
$m=D-91,r=8$ on every segment, giving checked_cube. It checks the rest of
OptionOK and solves the integer inequalities of lower_last and lower_switch
for the largest integer $v$ by floor division. Backward induction gives
Lower at zero for each sweep. The [search](sweep_search.py) is heuristic
and makes no claim of optimality.

## All sizes

With $d=116120845$, Deficit bounds the number of failures in digit two by
$3^{11314}2^{-d/65536}\le(85/4)U$. The checker raises this comparison to
power 256 and rounds $256d/65536$ down. Main/FinishGain.discard therefore
leaves at least $(21.5-21.25)U=2^{16154}$ separated routed leaves.

For $N\ge2^{399922+426760+3804}$ apply Tree/Range.count_large with
$C=426760\ge410000$ and $L=16154$. This gives

$$P=426760+3804+266-16154=414676.$$

Down to $N=2^9$ use Tree/Sprout.sprout_interpolate since
$12(399922+426760+3804)+320\le25P$. Below that the required floor is
zero. The floor conversion is the same as in Main/FinishGain.short_count.
