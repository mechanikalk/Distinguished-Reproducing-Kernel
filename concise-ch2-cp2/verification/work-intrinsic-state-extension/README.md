# Two anchors and the compact dual

[Adjoint signs](StateSign.lean#L50) · [Observed phase and operators](StateOperators.lean#L44) · [Reduced return tests](StateExchangeEntry.lean#L108) · [Theorem inventory](state-inventory.md) · [Expanded input](state-basis.md)

## Which operator is self-adjoint?

The answer depends on which form is used for the adjoint. Write \(P\) for the positive Hermitian form and \(N\) for the indefinite form with one positive and two negative slots. The table describes the generators on homogeneous coordinates in a returned frame. In the complex interpretation the hyperbolic boost \(B\) belongs to the \(\mathrm{CH}^2\) construction and the compact generator \(C\) to the \(\mathrm{CP}^2\) construction.

| Operator | Positive form \(P\) | Indefinite form \(N\) |
|---|---|---|
| Boost \(B\) | Self-adjoint | Skew-adjoint |
| Compact generator \(C\) | Skew-adjoint | Self-adjoint |

For each nonzero direction, [the sign proof](StateSign.lean#L50) verifies the transfer identities for all arguments and excludes the wrong sign already at \(x=Db,\ y=b\), where \(b=(1,0,0)\) and \(D\) is the generator being tested. The squared action has nonzero first component there. A scalar common to the two signs would equal its own negative and therefore vanish. This part uses only a returned table, so the signs by themselves cannot distinguish a real construction.

One further comparison gives the phase. Fix a live point \(y\), where the Lean condition says its incidence row cannot be empty. An observed incidence suffices. Take a copy \(v\) of the reading at \(y\) with a different row. The other copies are all \(w\) such that the pair \((w,y)\) gives exactly the readings of \((y,y)\). In Lean the test uses all dilation probes. A probe moves the second point and asks whether the first is incident with its image. The [copy theorem](StateRead.lean#L70) retains both table orders.

The [turn test](StateTurn.lean#L44) asks for a copy \(w\) for which

\[
   K(w,v)=s,\quad K(v,w)=t,\quad s\text{ and }t\text{ are incident}.
\]

Here \(K(x,y)=z\) abbreviates a ternary relation. The test makes no reference to complex numbers. [Both orientations](StatePhase.lean#L61) occur on this same set of copies. The output \(s\) represents a phase \(i\) and \(t\) represents \(-i\). These exhaust the choices. Swapping the outputs can be realized at a second, distinguishable row with the same anchor \(v\).

[The operator theorem](StateOperators.lean#L44) uses the actual forward output to couple the boost in direction \(a\) with the compact generator in direction \(ia\). It gives both product laws, and in particular
\[
                 C_{ia}^2=-B_a^2.
\]
Each generator is skew-adjoint for its own geometry's form. Its square is self-adjoint for that form. No global temperature hypothesis is needed for the conditional implication from this one turn.

## How much of the state do the anchors determine?

[One anchor always has indistinguishable alternatives](StateRank.lean#L36), even if all probes and both table orders are tested. [Two anchors](StateCoordinates.lean#L79) suffice whenever \(y\) is live and \(v\) is a copy in a different incidence row. Choose any two comparisons anywhere in the table. There is a point whose readings at \(y\) and \(v\) realize the two comparisons simultaneously. Any two such points have the same incidence row. This is uniqueness up to a row. Distinct names for a row are allowed.

In a frame with \(y=(a,0)\) and \(v=(a,b)\), both \(a\) and \(b\) are nonzero. For desired pairing values \(p,q\), [the calculation](StateCoordinates.lean#L36) solves
\[
        x_1 a^\dagger=p,\qquad x_2 b^\dagger=q-p .
\]
The proof obtains the frame through an existing return motion, uses the recovered division and difference relations, and transports the readings back. The rank here counts independent anchors in this class of tables. It presupposes a returned frame and does not prove that an arbitrary primitive relation has dimension two.

[Matching both readings](StateRank.lean#L66) forces all comparisons in both orders, including under any full reply. In particular, [a demand to clone one old point at every old anchor](StateRank.lean#L78) freezes the production of new rows once both anchors are present. Retaining every old comparison among the old points permits new points to have new relationships.

## Which update has a unique fixed state?

The [tested update](StateFixed.lean#L37) retains old points and adds all outputs of their pairwise comparisons. It also adds **every** endpoint reproducing a single old comparison at a live old anchor, with both orders and all probes identical. It is a specific operation on subsets of an existing table.

* From a live point, [two rounds suffice](StateFixed.lean#L49) for the whole carrier. From a nonempty state, an initial diagonal output supplies a live point. [Three rounds are sharp](StateSharp.lean#L77) from the silent origin.
* [The full carrier is the unique inhabited fixed state](StateFixed.lean#L83), with equality tested pointwise. The empty state also remains fixed. Simply adjoining table outputs has a proper inhabited fixed state on the same table.
* [Any finite target](StateDirectEntry.lean#L55) fits in three finite rounds, retaining all the ordinary outputs at each round. [Direct copies](StateDirectHistory.lean) can be assigned to all ordered pairs of old emissions at a common fresh diagonal anchor. Distinct pairs get distinct fresh rows. Any desired finite number of these extensions preserves old entries under every full reply. This asserts no choice of one infinite history.

The update that includes all matching endpoints is stronger than a requirement that some fresh relationships appear. Uniqueness here is relative to that update and that table. It does not establish uniqueness of the table, the state of the universe or its scalar field.

## Which conditions are still needed?

The [short formulation](StateExchangeEntry.lean#L108) proves the following equivalence with the previous growth datum.

```lean
cl_datum K ↔ ∃ e f o, OrbitEquation K e f o ∧ lg_repeat K e o ∧ lg_near K e ∧
  ∃ x, Links K e x ∧ e≠x
```

* The orbit equation identifies the original table with the prescribed return.
* The repeat condition says that each aligned point other than the origin can be recovered through an intermediate point by applying the same linked motion twice. The intermediate point determines the endpoint for all such motions.
* The local motion test moves each point incident with the first mark to an aligned point while maintaining the linked probes.
* One observed incidence between distinct points supplies both nontriviality and contact. The old [shared-neighbor condition is proved](StateExchangeReturn.lean#L53) by constructing an exchange from a motion and its inverse. The transverse mark may require a different representative on its line.

Keeping only distinct points in place of the last test gives [double negation](StateExchangeEntry.lean#L125) of the conclusion. The constructive passage to a positive observation is still open. [The singleton table](StateExchangeEntry.lean#L97) demonstrates why dropping nontriviality entirely requires care.

[An equivalent formulation](StateInput.lean#L60) uses a distinguishable copy and a [local test](StateTurn.lean#L37). Whenever a linked probe succeeds on two outputs, one from a copy to the second anchor and one from the second anchor to itself, it must also succeed on the outputs of a path to that anchor and back to the same copy that started that path. The copy used in this return can differ from the one in the original observation. [All linked tests together](StateTurn.lean#L78) are equivalent to the incident reversal and the existence, at every point, of a represented temperature response with odd first index and strictly smaller positive even second index.

| Checked case | All finite direct extensions | Incident reversal | Required responses | Full local test |
|---|---|---|---|---|
| [Real construction](StateEntry.lean#L38) | Yes | No | Yes, at 3 and 2 | No |
| [Construction with cyclic products](StateEntry.lean#L55) | Yes | Yes | No, already at the unit | No |
| [Constructed full example](StateEntry.lean#L90) | Yes | Yes | Yes | Yes |

In particular, the real construction satisfies the unique inhabited fixed-state theorem and the finite growth requirement together. A specific relation between the new outputs is needed to rule it out. The proof for the full example reuses a constructive model and has no field parameter. Selection of the complete complex field, a unique primitive geometric solution, and physical dynamics remain open.

## Verification

[Lean source for the joint replay](state-input.txt) · [Kernel log](state-replay.log) · [Full signatures and dependencies](state-audit.json) · [File hashes](SHA256SUMS)

All **94 new theorems and 10 definitions** across 26 modules have empty axiom lists. The [expanded input](state-basis.md) traces 52 definitions, five structures with their constructors, and 14 logical declarations. Definitions give terminology. A hypothesis requiring a table to satisfy such a definition still needs evidence.

The main elaboration imports no Mathlib or Drk. The dependency audit excludes the [37 listed modules](forbidden.txt), including the four-family search, even though some are present in the older elaboration environment. Removing the four model-specific roots leaves 4,551 submitted dependencies including 3,429 proofs, without the explicit field models. The joint replay follows this package's dependency graph. Its totals are separate from prior packages and the two historical checks.

Lean 4.29.1 started a fresh kernel with zero imports at trust level zero. It checked **14,578 submitted declarations** including **10,764 proofs** and generated 253 additional recursors, for 14,831 checks. It rejected a corrupted proof. The recording checks cover all 10,764 proofs, retaining each hypothesis. [The readback theorem](StateEntry.lean#L71) includes the input, an equivalent condition, the state law and the readback rule itself at arbitrary finite depth.

A conditional theorem can be recorded together with its conditions. This does not supply a missing condition, remove a dependency from an existing proof term or provide an internal justification of Lean's kernel. The main branch avoids declared axioms, including Lean's three usual ones. It relies on Lean's type theory and checking implementation.

### The historical statements

[Historical partition by original name](state-history.json) · [One exact recovery and the quotient boundary](quotient/README.md) · [Proposition equality helpers](helpers/README.md)

**4,845 of 7,343** historical names have proofs at their original statements without declared axioms. This includes conditional theorems and generated helpers. The new recovery is the empty coordinate subspace membership helper, proved by reflexivity after repairing two supporting proofs. The historical comparisons use older libraries including Mathlib for elaboration and stay separate from the main branch.

| Remaining original statements | Count |
|---|---:|
| Types reaching a quotient primitive under the archived definitions | 2,334 |
| Generated equalities of propositions | 162 |
| Unrestricted search and completeness statements | 2 |
| Total | 2,498 |

Among the 2,334 types, ignoring theorem bodies still leaves paths to choice in 1,939 cases and quotient soundness in 510, with overlap. The 386 that retain a quotient primitive without a surviving axiom path are candidates for further proof replacement. The path test is specific to the archived definitions. It is not a proof of logical independence.

Of the 162 proposition equalities, 153 now have proofs of the corresponding biconditionals. These preserve the binders and both propositions. They do not count as proofs of the original equalities. The separate inlining experiment removes the 162 helper names from 169 historical consumers but retains their original axiom dependencies.

## Recheck

Run the portable evidence and checksum check in the extracted directory with Python's standard library.

```sh
python3 -B check_state.py
```

This checks source reconstruction against the pinned [parent archive](GrowthClosure.zip), both supplements, the historical partition, audit data and hashes. A fresh Lean replay requires the original verification workspace, installed toolchain and compiled parent modules referenced by [lean.sh](lean.sh) and [lean_path.txt](lean_path.txt).

```sh
ulimit -s 65520
python3 -B replay_state.py
python3 -B quotient/replay_quotient.py
python3 -B quotient/replay_boundary.py
python3 -B helpers/replay_helpers.py
python3 -B helpers/replay_helpers.py --consumers
```
