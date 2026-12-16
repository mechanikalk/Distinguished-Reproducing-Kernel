# A self-adjoint boost square and a skew-adjoint compact product

[Operator theorem](ReturnMidOperators.lean#L54) · [Closed example](ReturnMidEntry.lean#L59) · [Counterexample](ReturnMidGap.lean#L38) · [Statements](mid-inventory.md) · [Dependency report](mid-audit.json)

## Where the two operators occur

In the recovered homogeneous coordinates put \(h(x,y)=x_1y_1^\dagger+x_2y_2^\dagger\) and \(H_\pm((t,x),(s,y))=ts^\dagger\pm h(x,y)\). Here CH² and CP² refer to the intended complex realization of the algebraic chart. The boost and compact generators are
\[
  B_v(t,x)=(h(x,v),tv),\qquad C_v(t,x)=(-h(x,v),tv).
\]
The inherited theorem `joint_realize` gives the following signs.

| Generator | Positive form \(H_+\) | Indefinite form \(H_-\) |
|---|---|---|
| Hyperbolic \(B_v\) | self-adjoint | skew-adjoint |
| Compact \(C_v\) | skew-adjoint | self-adjoint |

For \(v\ne0\) the two signs are exclusive. Each generator is skew-adjoint on the form it preserves infinitesimally. The signs alone also work over real scalars. The [unique reflection](ReturnMidReflection.lean#L101) \(J(t,x)=(t,-x)\) is determined by \(H_+(Jx,y)=H_-(x,y)\). It is self-adjoint on both forms, satisfies \(J^2=1\) and [exchanges the generators](ReturnMidReflection.lean#L88) by precomposition.

**One operator from each side, with the same signs on both forms.** For a returning chart with the incidence growth property below, Lean constructs one phase \(i\) and proves that for every direction \(v\)
\[
 \underbrace{S_v=B_v B_v}_{\text{hyperbolic only}},\qquad
 \underbrace{A_v=C_{iv} C_v}_{\text{compact only}}
\]
satisfy
\[
 S_v^\dagger=S_v,\quad A_v^\dagger=-A_v,\quad
 A_v S_v=S_v A_v,\quad A_v^2=-S_v^2 .
\]
The adjoint identities hold against every pair of test vectors for **both** \(H_+\) and \(H_-\). The [proof](ReturnMidPure.lean#L46) uses the [reflection identity](ReturnMidWords.lean) \(A_v=J(C_{iv}B_v)=(C_{iv}B_v)J\). The construction of \(A_v\) contains only compact generators. The older mixed operator enters the proof.

For \(b=(1,0,0)\) and every live \(v\), the [two scalar readings](ReturnMidPure.lean#L83) \([S_v b]_0,[A_v b]_0\) are both nonzero. Their ratio \([A_v b]_0/[S_v b]_0=i\) determines the orientation. Before a reading the two orientations \(i,-i\) remain possible. The square identity is relative to \(S_v^2\). A rotation by a quarter-turn on the entire homogeneous space does not follow.

## How the phase is forced

Use the unit spatial vector \(U=(1,0)\) and the single input \(z=(0,U)\). For unknown \(u\), let \(A=C_u C_U\) and \(S=B_U^2\). The [calculation](ReturnMidSquare.lean) gives
\[
 (A^2z)_{\rm spatial}=(u_1^2,u_1u_2),\qquad (S^2z)_{\rm spatial}=(1,0).
\]
Requiring these readings to be opposite is [equivalent](ReturnMidTurn.lean#L55) to \(u_2=0,\ u_1^2=-1,\ u_1^\dagger=-u_1\). In particular the involution must move \(u_1\). Existence of a direction passing this one test is [equivalent](ReturnMidTurn.lean#L74) to the existence of one map satisfying both ordered product identities at all directions. In the recovered map \(d(v)=iv\).

The [growth test](ReturnMidCentral.lean#L61) uses the incidence graph alone. Start with a nonempty finite sample from one orbit of motions that act the same way in both slots. A motion must take the starting point to a fresh row, and a second application of that motion must reach some sampled point. This is required for every such sample. The [growth equivalence](ReturnMidOperators.lean#L45) on a returning chart is

```lean
(∃ x, mi_grow (Links K) x) ↔ FixedRoots (Links K) e f ∧ ∃ u, mi_quarter r.spine u
```

Here fixed roots means a square root fixed by the involution for every represented norm. Thus the operator result derives the quarter-turn from growth. It requires neither a separate sign assumption nor a temperature response. The full datum supplies growth by [mi_recovery](ReturnMidCycle.lean#L40). The [closed witness](ReturnMidEntry.lean#L59) uses the previously constructed countable model. Its existence proof does use that model's thermal result.

## Reproducing the relationships

Let \(Q\) be the compact incidence relation. Write \(Q_M(x,y)\) when \(Q(x,t)\) for some \(t\) with \(M(y,t)\). An admissible reassignment uses a total, onto motion \(M\) along directions. The pair consisting of \(M\) and its converse must preserve \(Q\) on the two slots. This makes \(Q_M\) symmetric. Two resulting tables count as equivalent if a single total, onto correspondence preserves and reflects every incidence. [All definitions of the test](mid-inputs.md) use just the binary relation and ordinary logic.

1. The [exchange test](ReturnMidExchange.lean) identifies self-adjoint scalars. On the partner tables a [hyperbolic zero](ReturnMidPoles.lean#L38) on an exchanged pair detects a norm. A [compact zero](ReturnMidPoles.lean#L53) detects its opposite. The same motion must work in the test and in its witness.
2. In \(Q_M\) these two possibilities are an [antipodal contact and a loop](ReturnMidObservable.lean), respectively. Two classes are always present on a returning chart, represented by the identity and the opposite unit. [Changing both inputs](ReturnMidTransport.lean#L57) by the scale obtained from a norm preserves every output label of both modified comparisons.
3. [At most two classes](ReturnMidClassify.lean#L83) is equivalent to every reassignment having one of the two contacts. This is precisely the missing coverage of fixed scalars by norms and opposite norms. Equivalently, every admissible reassignment [has a loop or supports a new starting chart](ReturnMidRestart.lean#L78). No choice of representatives for an infinite family is used.
4. The [recovery criterion](ReturnMidCycle.lean#L40) combines whole comparison, orbit growth and that last disjunction. The [conclusion](ReturnMidCycle.lean#L57) is stronger. In the absence of a loop the new relation satisfies the full binary datum. The [binary version](ReturnMidBinary.lean#L70) works without an initial ternary table.

The [closed counterexample](ReturnMidGap.lean#L38) has continued expansion, both ordered product identities, orbit growth, and decay exactly for \(j<i\). The \(3/2\) response at the unit fails. A third inequivalent symmetric assignment has neither contact and admits no starting chart at any marks. Nevertheless all admissible assignments [agree](ReturnMidInvariants.lean#L69) on the specified paired motions, turn predicate, intrinsic addition and growth. Thus these particular symmetries and growth conditions alone cannot imply the full return criterion. This result concerns the displayed motion predicates. It does not classify arbitrary automorphism groups.

## Inverse laws and records

For simultaneous motions on the partner tables that may initially reverse a cell, [surjectivity up to equality of rows](ReturnMidSurjFrame.lean#L86) follows from totality and the two comparison laws. [Both unit and inverse laws](ReturnMidSurjAction.lean#L87) hold on row-saturated actions. The unit is equality of rows. [Exact inverse laws on names](ReturnMidSurjNames.lean#L48) follow when rows separate names. On this chart separation is equivalent to the disjunction of equality and inequality for each pair of names. The constructed example supplies it through an explicit enumeration with a left inverse.

[Finite recording](ReturnMidEntry.lean#L39) includes the local cycle, its equivalence with recovery of the ordered products, the restart criterion and the rule for reading back records. Recording an equivalence does not prove either side without a supplier. The argument still uses Lean's type theory. The results leave open uniqueness of the analytic CH²/CP² realization, completeness of the scalars and an absolute physical length scale. No exhaustive classification of symmetric spaces is invoked.

## Verification

* The [replay](mid-replay.log) covers 115 theorems and 13 definitions in 30 modules. All 128 axiom reports are empty. The 126 general declarations have no model in their dependency closure. The two examples are closed theorems. The [source](mid-input.txt) was replayed twice, including once from a clean source copy. The inputs, logs and reports matched byte for byte.
* The kernel checked 6,914 submitted declarations, including 5,160 proofs, and 90 generated recursors in an empty environment at trust level zero. It rejected a corrupted proof. Proof recording checks cover all 5,160 proofs. The intrinsic closure has no Mathlib, Drk, opaque declarations, quotient primitives, placeholders, `propext`, `Classical.choice` or `Quot.sound`. The audit separately checks that [mi_operators](ReturnMidOperators.lean#L54) does not use `Temperature.Response`, `mi_two` or the full return criterion.
* The [historical ledger](mid-history.json) retains 4,908 of 7,343 statements. Of the 2,435 unresolved statements, 2,271 have dependencies in their types, 153 are filtered helpers, nine are open repairs and two are search statements. The [type comparison](types/README.md) replays 21 exact historical types with quotient soundness and propositional extensionality. Five completeness statements are individually equivalent to one restricted fixed-point existence claim. The [logic comparison](legacy/README.md) studies literal truth codes under six helper hypotheses and double negation elimination. These separate historical comparisons use selected Mathlib and Drk declarations. They add no unconditional credit.

After extraction the saved evidence and manifest can be checked offline with

```sh
python3 -B check_mid.py
```

For fresh kernel checks on this installation run

```sh
ulimit -s 65520
python3 -B replay_mid.py
python3 -B legacy/replay_legacy.py
python3 -B types/replay.py --replay
```

The [previous archive](ReturnOrbit.zip) is pinned by SHA-256. Fresh elaboration requires the local Lean 4.29.1 installation in [lean.sh](lean.sh) and the compiled objects in [lean_path.txt](lean_path.txt). The comparisons also require the historical compiled workspace. The offline check uses the included evidence and Python's standard library.
