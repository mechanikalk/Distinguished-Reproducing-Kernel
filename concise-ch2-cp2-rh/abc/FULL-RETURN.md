# When does one quarter-turn return suffice?

The [earlier identification](IDENTIFICATION.md#what-the-quarter-turn-return-identifies) used the gap between a return and the unit. There is also an exact identification using the **return itself**. The distinction matters because the selected height nine never divides a return.

Write $N(x)=x^2+1$. This is [the value forced by the paired motion](AbcReturnJoin.lean#L22) for every recovered quarter-turn. All variables here are recovered counts and equalities of counts mean row agreement. Let $S_k$ consist of the heights picked by the [four residue readings and the power comparison](AbcCommonHeight.lean#L18). Equivalently, $c\in S_k$ if some coprime positive sum $a+b=c$ has $\operatorname{rad}(abc)^{k+1}<c^k$.

**[The identification](AbcReturnSquare.lean#L82)** is

$$
\mathrm{AbcUniform}
\quad\Longleftrightarrow\quad
\forall k>0\;\exists x\;\forall c\in S_k\;\forall y,\qquad
c\mid N(y)\ \Longrightarrow\ c\mid N(x).
$$

In words, at each index, can one output meet every selected height image that any output meets? The [test](AbcReturnMaximum.lean#L28) uses the same motion as the [original quarter-turn construction](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/blob/fe8b724b12f5a8f1963a34989a81b03f012052b8/concise-ch2-cp2-rh/odd-perfect-landau/OPColumnReturn.lean#L19). It requires no prime value of $N(x)$. The return is always positive, even for input zero.

The proof establishes the equivalence. It also supplies a single output for **every bounded set** of tests. The question of one output at a fixed index with no cutoff remains open.

Here is the distinction at $k=5$.

| Sum | Radical | Why selected | Can the height divide a return? |
| --- | --- | --- | --- |
| $1+8=9$ | $6$ | $6^6<9^5$ | No. [Three divides no return](AbcColumnTurn.lean#L18). |
| $1+288=289$ | $102$ | $102^6<289^5$ | Yes. $38^2+1=5\cdot289$. |

The second height imposes a divisibility condition on the common output. The first imposes none. The table illustrates the test. The proof below works independently of these examples.

## Why the restriction still detects abc

If ordinary abc holds, [the existing height bound](AbcTail.lean#L56) bounds $S_k$. Use [one return for that entire prefix](AbcReturnMaximum.lean#L68).

Conversely, [it suffices to cover the roots of selected squares](AbcReturnSquare.lean#L20). For a fixed $p>0$ suppose one full return $n$ satisfies

$$
z^2\in S_p,\qquad z^2\mid N(y)\text{ for some }y
\quad\Longrightarrow\quad z\mid n .
$$

Consider a positive primitive sum of squares $a^2+b^2=z^2$. The [norm reading](AbcNormRoot.lean#L18) inverts $b$ modulo $z^2$. It supplies $y$ with $z^2\mid y^2+1$. If the unit comparison fails for this decomposition, its height belongs to $S_p$, so $z\mid n$ and $z^2\le n^2$. The [bound on all primitive sums of squares](AbcReturnSquare.lean#L61) therefore uses one coefficient $(n^2)^p$. This includes the sums where the unit comparison already holds.

[The Gaussian construction](SQUARES.md#constructing-an-observation-for-every-original-sum) reaches this family from every original sum. [Two descents](AbcTurnUniform.lean#L21) use the output $n$ chosen at $p=4k+3$ and give the coefficient $2^{k+1}(n^2)^p$ at $k$. No multiplicity restriction occurs. The argument explains why excluding all the impossible tests, including nine, still leaves an equivalent question.

[Restricting further to the actual lifts](THREE-READINGS.md) allows a different input through each square cutoff $H^2$, provided it is at most $H$. The proof counts these selected heights and constructs a covering input with a larger bound.

## Combining all attainable tests through a cutoff

A positive modulus $d$ is attainable if some full return is divisible by $d$. This is exactly [the existing root test](../number-theory/CountRoot.lean#L19). It is [decided by scanning below the modulus](AbcReturnDecide.lean#L33) because passing to the remainder preserves the square and its sum with the unit modulo $d$.

[Two attainable moduli $a,b$ have a common return](AbcReturnJoin.lean#L51), including when they share prime powers. Different successful inputs may have incompatible residues. The proof does the following.

1. [Remove the gcd](AbcReturnSplit.lean#L19) to get coprime factors. Restore its prime occurrences one at a time, each on a side that keeps the other side coprime. This yields $u\mid a$, $v\mid b$, with $\gcd(u,v)=1$ and both $a,b$ dividing $uv$.
2. [Combine the input residues](../number-theory/CountCRT.lean#L95) only at $u,v$. The new output is divisible by both coprime factors, hence by $uv$. The allocation of tied factors can vary. The set of joint divisibility tests is unchanged.
3. [At a successor cutoff](AbcReturnPrefix.lean#L18), retain the previous output as one modulus. If the new test is attainable, combine the two. Otherwise keep the previous output. This also allows any given full return to be retained as a divisor.

Thus for every cutoff $H$, [one input](AbcReturnPrefix.lean#L59) works simultaneously for every positive $d\le H$ occurring at any input. It can be chosen before all indices and decompositions.

For example $5$ divides $N(2)=5$ and $13$ divides $N(5)=26$. Both divide $N(8)=65$. Through $13$ the attainable positive moduli are $1,2,5,10,13$. The single return $N(57)=3250$ covers them all. These numbers illustrate the proof and supply no premise.

## What is unique

For a positive count $u$ consider the gcds of $u$ with every full return. [A greatest one under divisibility](AbcReturnPart.lean#L45) exists, is attained, and is unique up to rows. Write it as $G(u)$. The maximizing input can vary. A return $n$ realizes this greatest gcd exactly when $G(u)\mid n$. Moreover $u\mid v$ forces $G(u)\mid G(v)$.

Take the [first passing input](FIRST.md) $X_k(h)$ from the earlier gap test. For any fixed $H$, [one return $n$](AbcReturnMaximum.lean#L37) realizes

$$
\gcd(X_k(h),n)=G(X_k(h))
\quad\text{for every }k\text{ and every }h\le H.
$$

Indeed, a positive common multiple through $H$ passes the gap test at every index, so every one of these first inputs divides that multiple. The [simultaneous gcd construction](AbcReturnPart.lean#L29) works on all its divisors.

[Reversing the order of the choices](AbcReturnMaximum.lean#L22) gives a third identification of abc. For each $k>0$, can one $n$ realize the displayed equality for every $h$? If so, take a selected attainable square $c=z^2$ and set $h=c$. Then $z^2\mid X_k(c)^2$, hence [the root divides the first input](AbcFanDivisor.lean#L21). It also divides some full return. Consequently [it divides the maximizing output](AbcReturnSquare.lean#L37). This is precisely the square test above.

[The returning collection in the thermal proof](../thermodynamics/ThermalReturnGreatest.lean#L25) is a predicate on rows. Its precision law allows the witness in that collection to depend on the precision. Here the witness is one output row that must work at all cutoffs. The thermal theorem supplies no such count. No thermal proof enters the abc package.

## Why the index matters

[Selected attainable squares have arbitrarily large roots when the index may vary](AbcReturnEscape.lean#L44). Starting from any $H$, the [linear construction](AbcLinear.lean#L72) supplies $1+b=c$ with $c>(H+4)r$ for $r=\operatorname{rad}(bc)$. Put $p=2r$. The [power comparison](AbcReturnEscape.lean#L19) gives

$$
(2r)^{p+1}\le (4r)^p<c^p
$$

because $p\le 2^p$. The Gaussian square with the odd unit second has height $z^2$ with $z=c^2+b^2>H$. A unit estimate there at $4p+3$ would descend to $c^p\le (2r)^{p+1}$. Thus $z^2$ is selected, and the norm supplies its attainment. Taking $H$ to be any proposed output rules out using that output at **all** indices. This construction allows the index to depend on the proposed output.

[The public laws](AbcReturnLaws.lean#L18) include the finite constructions, uniqueness, examples and identifications. [The general theorem](AbcReturn.lean#L33) derives them before recording. [The closed instance](AbcModel.lean#L18) applies the same result. The first unsupplied witness is a full output covering every attainable selected height at one arbitrary fixed positive index.
