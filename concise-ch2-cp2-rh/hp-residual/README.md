# What the remaining observation generates

[Hilbert–Pólya plan](../hilbert-polya/README.md) · [Premise audit](PREMISES.md) · [Lean statement](HZReturn.lean#L31)

At the seventh power of $1+i$, the two old signs account for only $1/7$ of the unit observation. The [sum calculation](../hp-aggregate/README.md) measured the missing $6/7$. Does that number describe a direction we can reach before finding any of the other eigenvalues?

**The remaining column and its successive outputs determine exactly the part of the original midpoint family perpendicular to the selected modes.** At the seventh power its first successor already gives another direction. Both statements use the original scalars.

## The comparison on one order

Fix the doubled action $A$ and its unit midpoint $N$ before selecting any modes. Write $\mathcal C(N)$ for the [columns determined by the orbit](../hp-midpoint/HMOrbit.lean#L54). These are the observed tests preserving every proportionality that holds on $N$ and its successive outputs. Choose a finite family $S$ of distinct signed eigenvalues of the action on $\mathcal C(N)$. Every listed value must occur there. The family can be empty.

For **any** observed column $U$, ask for a column $B$ passing two tests.

1. Its reading against every representative at every selected value is zero.
2. Its reading against each observed column passing the first test equals the original reading of $U$.

The [two tests](HZCut.lean#L29) mention neither a sum formula nor the orbit of the answer. They select $B$ uniquely up to equality of the weighted entries in both slots. In the equations below, $P_SU$ denotes any such answer and $S^\perp$ denotes the observed columns passing the first test. The [projection theorem](HZProject.lean#L57) gives

$$
P_S^2=P_S,\qquad
\langle P_SU,V\rangle=\langle U,P_SV\rangle,\qquad
AP_SU=P_SAU.
$$

Here $P_S$ retains the part **perpendicular** to the listed modes. The equations compare all representatives of the corresponding relations. They require no choice of a function on equivalence classes.

For $T=P_SN$ the [orbit comparison](HZModes.lean#L64) gives

$$
\mathcal C(T)=\mathcal C(N)\cap S^\perp .
$$

The action there is total, has unique output by measured rows and agrees with its algebraic adjoint tested within this family. The [eigenpair equivalence](HZModes.lean#L23) keeps exactly the original eigenpairs whose values differ by rows from every listed value. Both directions compare the same input and output. They require no procedure deciding membership in $S$.

## Why this follows

[Remove one component](HZRemove.lean#L44) by projecting $U$ against one representative. The old [comparison at a fixed value](../hp-weight/HWExchange.lean#L20) forces the same result against all other representatives. A component can vanish. The [difference construction](HZDifference.lean#L42) works for an arbitrary observer and preserves the original family when the input belongs to it. [Induct on the given enumeration](HZBuild.lean#L23). Orthogonality keeps all earlier readings zero.

Testing two candidates against themselves and each other gives [uniqueness](HZCut.lean#L34). Testing two observers against one another's remaining columns gives [symmetry](HZCut.lean#L51). A zero reading stays zero by the [original step comparison](../hp-aggregate/HYOrbit.lean#L28). Move the action to the other side of the pairing to see that the [second test also propagates](HZCut.lean#L69). This proves commutation without assuming a basis.

For the [first inclusion](HZOrbit.lean#L34), every step from $T$ stays in $\mathcal C(N)$ and perpendicular to $S$. All the tests determined by those steps inherit both properties.

For the [reverse inclusion](HZOrbit.lean#L62), take any two observers agreeing along the orbit of $T$. Project **the observers** by the same two tests. Commutation matches each original step with a [step from the remaining column](HZOrbit.lean#L23). Symmetry now says the projected observers agree on the original orbit and hence on all of $\mathcal C(N)$. On a perpendicular column, the projection preserved each reading. The original observers therefore agree on it. This explains why cutting only the original midpoint would have left a gap in the proof.

## What arithmetic adds

On a prime power with positive repetition count $a$, let $W$ be the previously constructed sum for $k$ selected signed values. The [subtraction test](HZGap.lean#L45) and [uniqueness](HZGap.lean#L62) give, for every representative of $T$,

$$
W+T=N,\qquad
\langle T,T\rangle=\langle T,N\rangle=g,\qquad
k+(2a)g=2a.
$$

Each equality stands for a comparison on the recovered rows. If $T$ is itself a mode in its own family, [it is its entire projection of the original unit](HZMass.lean#L23). Its weight must then satisfy $(2a)g=1$. Consequently $k+1=2a$ is necessary. The proof does not infer an eigenstate from the count alone.

The [closed example](HZReturn.lean#L90) uses the original pair at $h^2=3$ on the seventh power. With $a=7$ and $k=2$ it gives $7g=6$ and $g\ne0$. The [first successor](HZSeventh.lean#L56) fails every scalar proportionality to $T$ even if we test only against the family determined by $T$. A proportional successor would force $2+1=14$.

## Independent coordinate checks

The [rational calculation](test_coordinates.py) tests this construction on eight choices of modes at the second power and on the old pair at the seventh. The latter gives rank fourteen for the original orbit and twelve for the remaining orbit. Even steps alone give rank six. The calculation also recovers $T$ directly from the old action by setting $X=3-A^2$ and $q(X)=X^6-14X^4+56X^2-56$. It verifies $T=N+q(X)N/56$ and $q(X)T=0$. No roots of the cubic in $X^2$ enter this calculation.

Swapping which sign is removed at the second power preserves the position entries, squared norm, midpoint reading and orbit rank. It changes the response entries and fails the first test at the intended mode. The rank and polynomial checks are outside the Lean proof.

## Next comparison

The remaining family exists before its spectral decomposition. The immediate scalar question is which new modes can arise while preserving the original readings. In the [seventh-power example](../hp-weight/SEVENTH.md), splitting the residual polynomial already requires resolving the cubic obstruction. A rank computation cannot supply the missing signed values.

There is a second question about the global domain. The original two signs occur at the prime and again at its seventh power with different measured weights. The [mixed observation test](../hp-common/README.md) shows that locally represented readings at a common sign cannot preserve the original unit values and reverse across unequal repetition counts. It remains to derive which changes of scale are compatible with the action. The construction here takes place on one order at a time. A common completed space, a densely defined self-adjoint action on it, discreteness and the arithmetic correspondence with all zeta zeros including multiplicity remain to be proved.

## Verification

**2026-12-19** · The [fresh guarded replay](../verification/hp-residual/replay.txt) compiled 314 sources. All 36 local declarations reported no axioms. The general proof checked 4,077 declarations including 3,323 theorems without native naturals or the field model. The full replay checked 7,329 declarations in an empty kernel and recorded 5,764 theorem statements. It verified all three input domains and rejected a corrupted public proof. Five incomplete memory readings led to discarded objects and successful guarded retries. Peak recorded child RSS was 993.5 MiB under the 9,536 MiB limit.

The [saved inventory](../verification/hp-residual/summary.json), 36 package tests and three independent coordinate tests passed. See the [dependency audit](PREMISES.md#dependency-audit) for suppliers and remaining host rules.

Run from this copy with the [prepared compiler and archive](../polarization/README.md#verification).

```sh
python3 -B audit/datum_lock.py
python3 -B audit/test_datum_lock.py
python3 -B hp-residual/check_residual.py --build HZReturn.lean
python3 -B hp-residual/check_residual.py --replay
python3 -B hp-residual/check_residual.py --inventory
python3 -B hp-residual/test_residual.py
python3 -B hp-residual/test_coordinates.py
```
