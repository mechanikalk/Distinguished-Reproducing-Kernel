# Current research goals

Both goals start with the unchanged [selection input](../polarization/RHPolarSelection.lean#L46) at revision `4fe8bb34e237fd70fa1e1bedb40c763a40bf5e69`. Follow the [development guide](../DATUM-DRIVEN-LEAN-DEVELOPMENT.md) and [contributor rules](../AGENTS.md) in each package independently. Neither goal supplies premises for the other.

## Prove ordinary abc

For every positive recovered count $k$, derive one positive count $C_k$ such that for every coprime positive sum $a+b=c$ we have $c^k\le C_k\operatorname{rad}(abc)^{k+1}$. Supply the exact distinct-prime radical and all intermediate constructions, including arbitrary prime multiplicities. **Open.** The [abc development](README.md) constructs the radical and [reduces the bound](AbcReduction.lean#L58) to a height question for products. [The first two grouped indices](AbcGroupHeight.lean#L126) have no exceptions. The [finite reduction](DIGITS.md) works for all indices.

### Identification in the original relation

[One column at each index](IDENTIFICATION.md) is equivalent to ordinary abc. [Every bounded selection](AbcCommonColumn.lean#L45) already has a common column. [The linear comparison](AbcCommonLinear.lean#L25) shows why this alone cannot give a global column. The open case is [the power comparison](AbcCommonHeight.lean#L52) on all heights.

[The quarter-turn identification](AbcColumnUnit.lean#L50) asks for one positive input per index whose return has the same residue as the unit at every selected height. [The gap from the unit](IDENTIFICATION.md#what-the-quarter-turn-return-identifies) supplies a common count. The full return misses height nine from index five on.

[One square per selected original height](SYMMETRIC.md) gives an exact test. For each positive index and every sufficiently large $Y$, one input $x$ passes through every cutoff up to $Y$ with $x<(Y^4)^V$ and $V^2<Y$. The condition $4x\le Y^2$ remains open.

[For the lifted squares](THREE-READINGS.md) an input through $H$ covering every selected lift through $H^2$ at all sufficiently large $H$ is equivalent to abc. The input can vary with $H$. A finite construction gives an input below $Y^V$ through $Y$, where $V^3<Y$. The smaller input remains open.

[The same quarter-turn output](FULL-RETURN.md) can cover all attainable tests through any chosen cutoff. At each fixed index it would suffice to find one output divisible by every selected height dividing some output. The [equivalence](AbcReturnSquare.lean#L82) holds even when testing only the roots of the attainable selected squares. [Examples with varying index](AbcReturnEscape.lean#L44) preclude using one output for all indices together.

[The prime factors that enter the least input](PRIME-CHANGES.md) are known exactly through any cutoff. For arbitrarily large $K$, it suffices to find a power of two $V\ge4$ and an index $j$ with $KV\le j+1$ for which primes $1$ modulo $V$ eventually cease to enter the successive quotients. The [alternative bound](AbcRayTest.lean#L28) only asks for polynomial growth of divisors supported on those primes, with a fixed degree for all $K$. Both tests remain open.

[All powers of each prime](PRIME-POWERS.md) now have an exact cutoff test. For one $B$ passing every doubling, each prime power is at most $Y$. For primes one modulo $V$, the resulting $B\le Y^{\omega(B)}$ with $\omega(B)V<Y$ gives a fixed power estimate through $Y\le(E+1)V$. [Eventual control](AbcLayerTest.lean#L19) is open.

[The simultaneous power tests](FINITE-POWERS.md) determine a unique row at each positive cutoff. Each candidate $a\le Y$ needs only degrees $2^t<a^2$ at the first eligible index. [Controlling this row across cutoffs](AbcLateLaws.lean#L47) remains equivalent to ordinary abc.

[Intervals of agreement](QUIET.md) now exist at every sufficiently large scale. The number of exceptional heights through $2N$ is below $\sqrt N$ for every fixed positive index. The missing implication is that the changes cease altogether.

[The least positive input](FIRST.md) is now determined up to row agreement at every cutoff. A common input exists exactly when that least row stops changing. [The short interval criterion](AbcFirstPolynomial.lean#L21) needs some fixed positive $E,F$ with a passing input $x\le u^E$ on $F(c-u)\le u$, $c\ge u$, at all sufficiently large selected starts $u$ for each index. [The available exponent](AbcFirstPolynomial.lean#L63) is $2U$ with $U^2<u$. Replacing it by a fixed exponent remains open.

[The two squares together](RESIDUES.md) force $p=2^t$ distinct divisor squares at index $j=2p(k+1)-1$ for each selected source height at $k$. Each of the $p$ lifts of a single residue occurs. [The open step](RESIDUES.md#the-open-step) is to find, for arbitrarily large ratios $(j+1)/p$, a fixed pair of parameters where all sufficiently late windows fail full coverage.

### Repeated factors and gaps

The [same three images](AbcGapImage.lean#L41) determine a unique row for the repeated factors when the common multiplier is the radical. [Iteration](ITERATION.md) recovers this radical as the least positive multiplier whose iterates admit the unit gap. A common multiplier $2^k$ is [proved for the class](AbcPairUniform.lean#L20) where the larger two terms have cube-free product, with no multiplicity restriction on the smaller term. For the product $m$ of the larger two terms, [the same bound](AbcPairResidual.lean#L19) holds when $(m/\gcd(m,r^2))^k\le r^2$. The [remaining estimate](AbcOutside.lean#L21) needs one multiplier for all sums and all positive $s$ whose iterates admit the unit but for which no allowed factor $q^k\le s^2$ yields a positive gap within both summands at $s^2q$.

### Squares and distinct primes

[The norm comparison](SQUARES.md) proves equivalence with a bound $K^k\le H_k s^{k+1}$ for all primitive positive coordinates $x,y$ of a Gaussian square $G^2$, with $K=N(G^2)$ and $s=\operatorname{rad}(xyN(G))$. [The exact radical factorization](AbcNewFactors.lean#L46) gives a transfer with $C_k=2^{k+1}H_{4k+3}$. Constructing $H_k$ remains open. [The distinct-prime comparison](DISTINCT.md) allows one fixed factor per prime in the open estimate. It supplies a uniform multiplier when the larger summand is at most $D^{\omega(abc)}r$ for fixed $D$, and reduces the height problem on $c=9^{2^i}$ to the odd part of $c-1$. [Consecutive heights](FRESH.md) reduce this last family to a uniform estimate on $(9^{2^i}+1)/2$. All its divisors are $1$ modulo $4\cdot2^i$. This still leaves their multiplicities to control.

### Counting exceptions

[Counting at all heights](CENSUS.md) bounds the proportion of exceptions simultaneously for all exponents. Even a vanishing proportion leaves the height of the last exception at fixed $k$ open. [Counting multiples](MASS.md) gives a sublinear bound with a growing cutoff on the label, uniform in the exponent. The remaining estimate needs fewer than $Y$ large entries for every sufficiently large $Y$ at each fixed positive exponent. [The unrestricted count](MOMENTS.md) supplies $W^u<Y^{ku+5}$ for every fixed positive $k,u$. Closing the gap requires arbitrarily small ratios of the degree of the count bound to the exponent of the observations, as specified in [AbcDegreeRatio](AbcDegreeRatio.lean#L43). Digit patterns are an optional reformulation. The base variation is exploratory.

### Comparisons between sums

[The common gap of two sums](SLOPES.md) gives at most $k$ exceptions per fixed triple of remaining factors after removing one copy of each prime. [Counting by $z=c/\operatorname{rad}(c)$](OUTPUT.md) gives a sublinear number of entries for $z\le Y$ at each fixed exponent. [At one exact value](SLICES.md) the bound $(W+1)^{k+1}<z^k$ covers ordinary sums, labels through $\operatorname{rad}(z)^2$ and, for each fixed $N$ with a threshold depending on $N$, all labels if $z\le\operatorname{rad}(z)^N$. The [stronger estimate at each individual $z$](AbcOutputEmpty.lean#L19) is equivalent to ordinary abc and remains open. [One odd degree](RAISED.md) suffices if the estimate holds at every positive index for coprime sums of two powers of that degree. [Power spacing](SPACING.md) gives a common coefficient on the family admitting the scaled interval test. A proof that this test covers all sums with a fixed factor per prime remains open.

### Prime multiplicities and support

[Counting prime occurrences](OCCURRENCES.md) controls the least common multiple $L$ of their positive multiplicities. For any fixed positive $D,q$, the height estimate holds on $c\le r(D^{\omega(n)}L)^q$. The equivalent estimate on a positive member of the occurrence family remains open for general sums. [Common prime support](SMOOTH.md) gives an exact coefficient test for all sums with at most two distinct primes in the product. For arbitrary support the open step is an eventual linear bound on the number of ordered entries including every label.

[Counting by support size](SUPPORT-COUNT.md) reduces this to eventual absence of the first label above the quotient obtained by dividing the support parameter by the pair bound.

### Odd powers and the next exponent

[The prime counts](ODD-LIFT.md) determine the multiplicities from the original sum and isolate the excess $E$ on the new primes. A single coefficient works on simultaneous odd powers of degree $d\ge k+1$ with $E\le N\operatorname{rad}(abc)$ for each fixed $N$, where $a,b,c$ are the base sum. [Every sufficiently large occurrence of the selected label](AbcLiftStop.lean) violates each fixed coefficient at the next exponent. [The open step](AbcLiftReturn.lean) still includes all pairs lacking an odd representation of degree at least $k+2$.

### Power differences and two residue tests

The [transformation](FOLD.md) now supplies a power representation of a new sum from every input, at any prescribed degree and cutoff. [The remaining prime-degree estimate](FOLD.md#the-estimate-still-needed) concerns the unique count detected by comparing the roots at the degree and at each prime predecessor. The [equivalence](AbcFoldPrime.lean) includes both directions. The required common bound on repetitions is open.

### Repetitions measured at the original sum

[The simultaneous reading](DIRECT.md) identifies the contribution from prime degrees directly at any input. The [remaining estimate](DIRECT.md#the-question-still-open) can be restricted to an odd gap with a square quotient. For each exponent it needs one threshold valid for all the indicated pairs. [The test cases exist at every threshold](AbcDirectWitness.lean). The [equivalence](AbcDirectRestricted.lean) leaves the uniform bound open.

### Transferring the residue readings

[The simultaneous power test](WINDOW.md) recovers the radical as the first positive base giving three zero residues and a unit residue. Even a hit at an arbitrary positive exponent transfers to every covered endpoint. The open step is [uniform exclusion of sufficiently small bases](AbcWindowEarly.lean) for all large sums.

### Mixed residues and cube heights

[The mixed reading](BAND.md) detects two primes on opposite sides of one cutoff. It gives a lower bound for the first successful base and coefficient one on [an explicit family](AbcBandFamily.lean) with unbounded multiplicity. [The remaining test](AbcBandTest.lean) needs one threshold per index on sums with height $m^3$ and every prime at most $m$ in the product of the three terms. [The reduction](AbcBandTransfer.lean) covers every starting sum. The threshold remains open.

## Finish the quaternionic structure in Lean

Derive the operator algebra of the scalar and perpendicular quarter-turns on the recovered plane. Show how the generators arise, derive their relations and the multiplication law, and prove faithful four-coordinate representation over the fixed scalars, conjugation, norm, division away from zero and the family of unit imaginary quarter-turns. State explicitly which choices remain. **Proved over the recovered fixed scalar rows.** See [the derivation](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/blob/b50aad92b7e5c77e3f0fbc31eba583b9ef2706a3/concise-ch2-cp2-rh/quaternions/README.md), [the general theorem](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/blob/b50aad92b7e5c77e3f0fbc31eba583b9ef2706a3/concise-ch2-cp2-rh/quaternions/QuatReturn.lean#L50) and [the kernel inventory](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/blob/b50aad92b7e5c77e3f0fbc31eba583b9ef2706a3/concise-ch2-cp2-rh/verification/quaternions/summary.json). Identifying the fixed axis with the external real continuum would require further proof.

## Shared checks

For both branches derive the result before recording it. Require the actual witnesses, representative independence by row, a closed example, locked-input checks, guarded proof replay and negative controls. Keep the general results free of new premises, postulates, placeholders, external mathematics, new host rules and native arithmetic. Document outstanding dependencies and gaps.
