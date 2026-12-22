# When does the first input stop changing?

Fix a positive index $k$. Write $S_k$ for the heights picked by [the four readings and the power comparison](AbcCommonHeight.lean#L18). Equivalently, some coprime positive sum $a+b=c$ has $\operatorname{rad}(abc)^{k+1}<c^k$. A selected height records failure with coefficient one. A single selected height is compatible with ordinary abc.

The [quarter-turn return](IDENTIFICATION.md#what-the-quarter-turn-return-identifies) at input $x$ is $x^2+1$. Reading it against the unit at height $c$ asks whether $c\mid x^2$. All symbols here denote recovered count rows. The proof uses neither a list of primes nor a host number type to perform this test.

## The first input through a cutoff

Let $X_k(h)$ be the least positive input that passes at every selected height through $h$. This notation names a row. [Lean defines the row](AbcFirstInput.lean#L26) by a stronger property and [derives its existence](AbcFirstLeast.lean#L60).

$$
\forall y,\quad X_k(h)\mid y
\quad\Longleftrightarrow\quad
\forall c\in S_k,\quad c\le h\ \Longrightarrow\ c\mid y^2 .
$$

[Search](AbcFirstLeast.lean#L18) up to a positive common multiple of all positive counts through $h$. The successful inputs include this multiple. If two positive inputs pass, their gcd passes by [the gcd calculation on squares](AbcFirstGcd.lean). Hence the least one divides every other one. Its multiples all pass, including zero. The least row is [unique and divides all later least rows](AbcFirstLeast.lean#L85).

The [exact change at $c=h+1$](AbcFirstJump.lean#L44) is obtained from $x=X_k(h)$. Remove the part of $c$ already covered by $x^2$.

$$
d=\frac{c}{\gcd(c,x^2)},\qquad X_k(c)=xq,\qquad
q\mid t\quad\Longleftrightarrow\quad(c\in S_k\ \Longrightarrow\ d\mid t^2).
$$

For an unselected height $q=1$. For a selected height, $q$ is the first positive input whose square covers the full remaining factor $d$. This includes repeated factors of arbitrary order.

## The exact identification

At any one index, [a single input works for all selected heights](AbcFirstFixed.lean#L18) exactly when

$$
\exists x>0\quad\forall h\ge x^2,\qquad X_k(h)=x .
$$

If a common input exists, its square bounds every selected height. Take the least input $x$ through that bound. It too covers every selected height, so **its own square** already suffices as a cutoff. Conversely, for any selected $c$, read the stabilized input at a cutoff at least both $c$ and $x^2$. This yields $c\mid x^2$. By [the column identification](AbcColumnUnit.lean#L50), stabilization at every positive index is equivalent to ordinary abc. Such a row gives the coefficient $C_k=(x^2)^k$.

The other return theorems clarify what can be used here. [Existence](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/blob/fe8b724b12f5a8f1963a34989a81b03f012052b8/concise-ch2-cp2-rh/odd-perfect-landau/OPColumnReturn.lean#L50) and [agreement of the four prime tests](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/blob/fe8b724b12f5a8f1963a34989a81b03f012052b8/concise-ch2-cp2-rh/odd-perfect-landau/OPColumnMeasures.lean#L19) concern the return at a given input. [Clearing denominators](../RHZonalDenominator.lean#L26) uses [an enumeration](../RHIndexSum.lean#L31) built by adjoining one entry at a time. Neither result selects an input for all cutoffs. The separate branches are comparisons only.

## Which factors of the quotient matter?

A prime first enters at a [selected multiple of that prime](AbcRayBirth.lean#L26). For the [two tests using one class of primes](PRIME-CHANGES.md), choose a power of two $V\ge4$ and an index $j$ with $(j+1)/V$ arbitrarily large. The tests only concern factors that are one modulo $V$. They allow the modulus and index to change together before the threshold is chosen.

[Every additional copy](PRIME-POWERS.md) is determined too. A selected height carrying $p^{2n+1}$ through $Y$ is necessary and sufficient for $p^{n+1}\mid X_j(Y)$.

## What full returns detect on the first input

[The maximal gcd with a return](FULL-RETURN.md#what-is-unique) is forced by $X_k(h)$. For every cutoff $H$ one full return attains all these gcds at once, for every $k$ and $h\le H$. Whether one return can do so for all $h$ at a fixed $k$ is an equivalent form of the open question.

## A test on short intervals

[The local test](AbcFirstLocal.lean#L29) permits a different input at every start $u$. Choose two positive counts $E,F$ once. For every positive index $j$ allow its own threshold $Z_j$. At each selected $u>Z_j$, ask for an input satisfying

$$
0<x\le u^E,\qquad
c\in S_j,\quad u\le c,\quad F(c-u)\le u
\quad\Longrightarrow\quad c\mid x^2 .
$$

[This test is equivalent to ordinary abc](AbcFirstPolynomial.lean#L21). The forward direction uses boundedness of $S_j$ and can take $E=F=1$. The reverse direction uses the following unconditional result.

### What one selected height forces

[The interval theorem](AbcFirstCluster.lean#L44) chooses one positive $j$ for given $t,F,k$ with $k>0$, **before** the starting height $c\in S_k$ is supplied. For each such $c$ there exist $u\in S_j$ with $u\ge c$ and $u>1$, an endpoint $v\ge u$ with $F(v-u)\le u$, and a positive $B\ge u^t$ dividing every common multiple of the selected heights in $[u,v]$ at index $j$.

1. Put an odd summand second and [take an outer square](AbcFirstBranch.lean#L87) to obtain an even first summand. From an even first summand, [both squares](AbcFirstBranch.lean#L67) preserve selection at index $2k+1$ by descent. The two identities in familiar notation are
   $$
   4ab+(b-a)^2=c^2,\qquad 4ac+b^2=(a+c)^2.
   $$
2. [Iterate](AbcFirstTower.lean#L20) with $p=2^t$ and $m$ starting at one and changing to $4m+1$. The inner squares select $u=c^p$. The [induction](AbcFirstGrowth.lean#L81) keeps the forced divisor coprime to the first summand. On the outer branch that summand is $4ac$. Its recursively forced divisor is therefore coprime to $c^p$, so one can multiply by $u$ and still divide every common multiple. The resulting divisor is at least $u^t$.
3. An upper root $z\ge c+ma$ suffices for endpoint $v=z^p$ by the [square comparison](AbcFirstEnvelope.lean). To narrow the interval, first [make the even summand small](AbcFirstSmall.lean#L70) with $L=(F+1)pm$. This gives a selected sum of height $h\ge c$ with $La\le h$ at an index independent of $c$. If the first summand is too large, repeated outer squares raise the comparison $b\le La$ to $4L^2 B'\le LA'$ for a new pair $A',B'$. One inner square then suffices.
4. Use $u=h^p$ and $v=(h+ma)^p$. The [power gap estimate](AbcFirstNarrow.lean#L27) gives $F(v-u)\le u$. The [wider version](AbcFirstCube.lean#L81) uses $z=c^3$ directly for a sum with even first summand, keeping $u=c^p$.

Now take $t=2E+1$. A successful trial would give a positive common multiple $x^2\le u^{2E}<B$, [which is impossible](AbcFirstLocal.lean#L60). Thus every $c\in S_k$ forces a failed trial at some $u\ge c$ at the **same** index $j$ chosen for $E,F,k$. A threshold for that $j$ bounds all of $S_k$.

## Which divisors of the input must occur

Reading each square modulo the gap between two coprime squares tracks both branches simultaneously. [The resulting observation](RESIDUES.md) forces a whole set of residues among squares of divisors of the very same passing input. This measures which divisors occur even when the size estimate above leaves room for them.

## The open step

[What is proved unconditionally](AbcFirstBound.lean#L58) is that for each $k>0$ and all sufficiently large $N$, there is $U$ with $U^2<N$ such that $X_i(h)\le (2N)^U$ for every $i\le k$ and $h\le2N$. The [product](AbcFirstProduct.lean#L19) uses each selected height at most once. The [bound on the number of heights](QUIET.md) supplies the exponent. Since $2N\le N^2$, [the local trial succeeds](AbcFirstPolynomial.lean#L63) with $E=2U$ for all positive widths $F$, even at unselected starts.

The missing step is a **fixed** $E$ at one fixed $F$ for all indices, with a threshold allowed to depend on the index. [A common threshold is impossible](AbcFirstExample.lean#L21). Starting from $1+8=9$ at index five, for every $E,F,H$ the construction produces some index $j$ and selected $u>H$ where the trial fails. Here $j$ may depend on $H$. This leaves the fixed-index question open.

[The public laws](AbcFirstLaws.lean#L21) include the constructions and both identifications. They enter [the general proof](AbcReturn.lean#L33) before recording, and [the same closed instance](AbcModel.lean#L18).
