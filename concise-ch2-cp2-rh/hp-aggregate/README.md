# When the signed modes determine every reading

[Hilbert–Pólya plan](../hilbert-polya/README.md) · [Premise audit](PREMISES.md) · [Lean statement](HYReturn.lean#L31)

The [prime-power calculation](../hp-repetition/README.md) gives each sign weight $1/(2a)$ at a positive repetition count $a$. That still leaves two questions. Can the measured components actually be added on the original doubled graph? If their masses exhaust the unit, have we recovered all the readings determined by the midpoint?

Fix the constructed doubled graph for one order, or any copy with the [same ability to assemble tables](HYChoose.lean#L20). Restrict its action to the family determined by the unit midpoint $N$ and its successive outputs. For any finite list of $k$ distinct signed eigenvalues of this restriction, let $W$ be the sum of the midpoint projections. The [count comparison](HYAccount.lean#L66) gives

$$
\langle W,W\rangle=\langle W,N\rangle=m,\qquad
(2a)m=k,\qquad m+g=1,\qquad k+(2a)g=2a .
$$

Here $g$ is the squared gap from $W$ to $N$. The [complete test](HYSpan.lean#L33) gives three equivalent conditions.

- The signed list contains $2a$ values.
- The sum $W$ agrees with $N$ at every tested position in **both** slots.
- For every aligned factor, if two observed columns are proportional by that factor against all the selected modes, they are proportional by it against every column in the midpoint family.

Counts, factors and masses are measured rows. The last condition is the precise notion of completeness used here. It is a test on one finite observed space. The theorem leaves open whether every such order has enough distinct signed eigenvalues over its own scalars.

## Which earlier results enter

The [public proof](HYReturn.lean#L31) applies the unchanged [selection theorem](../polarization/RHPolarSelection.lean#L46) to recover both faces of the same object. It uses the earlier comparisons in two distinct ways.

- To measure a component, [return from an eigenstate to the trace](../hp-coefficient/HVLaw.lean#L86) on the same order. The [projection identity](../hp-weight/HWZero.lean#L44) and [repeated step](../hp-repetition/HXCompare.lean#L30) fix its weight. This is where the prime-power calculation enters the [comparison with the sum](HYPower.lean#L58).
- To decide which readings the sum determines, use the [change under one step](../hp-midpoint/HMSignal.lean#L34) and [move the action between the two slots](../hp-midpoint/HMOrbit.lean#L64). The [two self-tests](../hp-midpoint/HMRestrict.lean#L35) recover equality of weighted positions. This part works without a prime, trace or list of zeros.

The graph and its table construction precede both questions. The [closed example](HYReturn.lean#L83) uses the model only after the general proof.

## Constructing a sum

The earlier [index enumeration](../RHIndexSum.lean) adds scalar readings. To use the result as another test, we need one column representing that sum simultaneously for all observers.

1. [Build the positions along the order](HYChoose.lean#L47). At a single cell a witness can be repeated as a constant table. At a join the existing left and right selectors put the two tables together. This supplies a table of pointwise witnesses on the constructed positions, without a general choice rule.
2. [Add the weighted entries](HYRead.lean#L20) at each active position. Testing the resulting unit-weight table gives the sum of the old readings. The [sum of two states](HYAdd.lean#L62) and any [scaled component](HYCore.lean#L38) stay in the family determined by the midpoint.
3. For each selected signed value and each test, [measure the corresponding projection](HYTerms.lean#L24). All representatives give the same answer by the earlier comparison of modes at a fixed value. [The sum](HYTerms.lean#L40) must give the enumerated reading at every valid test. Two candidates agree on the weighted positions by testing them against one another.

The graph is fixed before choosing a list. An empty list is allowed. Distinctness means that two names selected for different entries have different comparison rows. No decision procedure for equality of arbitrary names is required.

## What the count measures

[An omitted value](HYDisjoint.lean#L44) distinct from every member is perpendicular to the current sum. Inserting its projection therefore increases the diagonal and the reading against $N$ by the same amount. At a prime power, [the arithmetic at that eigenvalue](HYPower.lean#L31) supplies this increment. It uses the zero of the trace **of the same order**, the changed columns, and the coefficient identity. No common weight is assumed by the public theorem.

[Induction on the enumeration](HYCount.lean#L38) constructs $W$ and gives $(2a)m=k$. The existing [gap test](../hp-weight/HWGap.lean#L17) supplies $g$. Its vanishing agrees with weighted equality at every position. The count detects this exactly. Once equality holds, [a further eigenvalue distinct from all selected values is impossible](HYAccount.lean#L23). This last statement is constructive and does not enumerate the remaining spectrum.

## Why testing the unit suffices

Suppose the sum recovers $N$. When two observed columns agree up to one common aligned factor on every listed mode, [the projected readings](HYSeed.lean#L65) give that proportionality against $N$. Moving the observer through the action multiplies its reading at a mode by the same self-conjugate value. [The adjoint comparison](HYOrbit.lean#L43) moves each successive step back to the observers. Thus proportionality propagates to every successor of $N$. The [definition of the observed family](../hp-midpoint/HMOrbit.lean) now gives it on the entire family.

Conversely, [the sum and the unit](HYHit.lean#L50) give the same reading on every listed mode. Only its own projection contributes. If the listed modes determine every reading, take the factor to be one and test those two columns against themselves and each other. This forces equality at every weighted position and recovers the count.

## Concrete checks

[The example](HYExample.lean#L39) uses $1+i$ and its seventh power at the same square $-3$. On each graph the two opposite signed values form a genuine enumeration. At the first power the two tests suffice. At the seventh they account for two of fourteen required values. This does not assert that twelve further values exist in the original realization.

The [independent coordinate checks](test_coordinates.py) use two copies of $1+i$. All sixteen subsets of the four signs $1,-1,\sqrt5,-\sqrt5$ are tested in exact arithmetic. Replacing $-\sqrt5$ by another copy of $+\sqrt5$ preserves every position and the reading against the midpoint. The response changes. The diagonal becomes $3/2$ and the remaining square is $1/2$. This illustrates why the count uses distinct values and the comparison includes both slots. No coordinates enter the Lean proof.

## First remaining implication

The [remaining orbit](../hp-residual/README.md) now supplies the entire perpendicular part of the midpoint family over the original scalars. How does that family split into signed eigenstates in an extension that preserves the old pairings? The [cubic calculation](../hp-weight/SEVENTH.md) gives a concrete obstruction to using only iterated quadratic extensions in that example. A resolution should construct the extension, compare alternative realizations on the old columns and supply enough distinct signs to meet the count. Finding a realization with fewer signs would exhibit the failure of this form of completeness on that realization.

Even exact recovery on every finite order would leave the choice of a common domain, its completion and the arithmetic identification of the spectrum with multiplicities. The signed values here still have twice the normalization of the target ordinates.

## Verification

**2026-12-19** · The [fresh guarded replay](../verification/hp-aggregate/replay.txt) compiled all 301 sources. All 47 local declarations reported no axioms. The general proof checked 4,047 declarations and 3,298 theorems without native natural numbers or the field model. The full replay checked 7,299 declarations in an empty kernel and recorded 5,739 theorem statements. It verified the three input domains against `polar_select` and rejected a corrupted public proof. The guard discarded two outputs after incomplete memory readings and recompiled them successfully. Peak recorded child RSS was 1,015.1 MiB under the 9,536 MiB limit. The saved [inventory](../verification/hp-aggregate/summary.json), 36 package tests and two coordinate checks passed.

Run from the RH copy with the [prepared compiler and archive](../polarization/README.md#verification).

```sh
python3 -B audit/datum_lock.py
python3 -B audit/test_datum_lock.py
python3 -B hp-aggregate/check_aggregate.py --build HYReturn.lean
python3 -B hp-aggregate/check_aggregate.py --replay
python3 -B hp-aggregate/check_aggregate.py --inventory
python3 -B hp-aggregate/test_aggregate.py
python3 -B hp-aggregate/test_coordinates.py
```

The [checker](check_aggregate.py) verifies the fixed input, the protected predecessor sources and the proof dependencies. The [controls](test_aggregate.py) exercise the statements, essential dependencies and independence of the comparisons. See the [premise audit](PREMISES.md) for the boundary of the result.
