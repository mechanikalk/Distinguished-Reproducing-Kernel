# Reviewing the compact-dual Lean proofs

[Formal input](particle-return/proof/InternalSelection.lean#L5770-L5775) · [Six results](#where-to-start) · [Arrow of time](arrow-of-time/README.md) · [Verification](#how-to-check-the-evidence)

Start with a type $X$ and a relation $Q(x,y)$. Different positions may represent the same row. The first thing to check is what the two return laws already require. The next is what [selection](particle-return/proof/InternalSelection.lean#L5770-L5796) supplies at every self-related position. The six packages below pursue different consequences of this same starting point. They can be read independently.

## What is given

1. **An entry exists.** There are $x,y$ with $Q(x,y)$. A diagonal entry is proved later.
2. **Entries return exactly.** For every $x,k,t$, the entry $Q(k,t)$ holds if and only if there are $o,d,z$ with a blank row at $o$, links from $(x,k)$ to $(d,o)$ and from $(d,o)$ to $(x,z)$, and $Q(t,z)$. [ActiveLink](particle-return/proof/InternalDirectionsAndRows.lean#L76-L84) tests agreement for **every binary predicate** invariant under the specified simultaneous projections.
3. **Local readings return exactly.** At each self-related $e$ and each $x$ in its direction, one table $T$ must work for every view-equivalent table $S$ and every $a$ in that direction. The allowed $T$ has the same views as $Q$ or is empty. Form the intermediate table by reading through $S$ into $T$. Reading through $T$ into that intermediate table at $(e,a)$ must [give back the entry](particle-return/proof/InternalSelection.lean#L5773-L5775) $S(x,a)$.

[Directions and agreement](particle-return/proof/InternalDirectionsAndRows.lean#L10-L25) explain where the tests apply. [SameViews and ReadThrough](particle-return/proof/InternalDirectionsAndRows.lean#L65-L90) compare whole rows and columns and describe how an intermediate row is used. These quantifiers over predicates and tables are part of the input. A reviewer checking a proposed example must verify both exact returns, even when the relation is symmetric.

## What selection supplies

Read past the first six lines of [polar_select](particle-return/proof/InternalSelection.lean#L5770-L5796). It proves that a unit exists and gives the construction at **every** $e$ with $Q(e,e)$. The local definitions of addition, multiplication and comparison use the relation and its views. The theorem identifies the two solution graphs cell by cell at the given unit, proves mutual recovery and tests the cubic exponent. The classification concerns those graphs for a given realization and unit. It does not identify every realization with one external field.

When a later proof introduces a frame or a marked origin, follow its calls to `polar_select`, `rax_solution_iff` and `au_criterion`. For instance, [the order proof](arrow-of-time/ThermalFeedbackComparison.lean#L130-L138) obtains these witnesses before using its geometric lemmas. A theorem with a frame in its arguments can be an intermediate step. The general entry below shows which inputs reach the final statement.

[Recording a proposition](particle-return/proof/InternalFoundation.lean#L6540-L6563) takes a proof of the entire proposition. Reading it back recovers that proposition with all its conditions. In particular, recording an implication preserves its hypotheses.

## Where to start

| Package and Lean entry | What the entry establishes | Scope to keep in view |
| --- | --- | --- |
| [Arrow of time](arrow-of-time/README.md) · [order](arrow-of-time/ThermalFeedbackComparison.lean#L91) · [reconstruction](arrow-of-time/ThermalReconstruction.lean#L298) · [exceptional pair](arrow-of-time/ThermalObservability.lean#L22) | The unit and its first compact diagonal together distinguish all scalar rows. The exceptional partner test first succeeds at the second step. The [blank first occurs at the third](arrow-of-time/ThermalThree.lean#L280). A global kernel action carrying any one stage into itself fixes every reached row up to row agreement. | Order concerns the specified iteration. Full recovery tests every original pair, even when the outputs are restricted to reached rows. |
| [Particle return](particle-return/README.md) · [two frames](particle-return/proof/InternalSimultaneous.lean#L1963) | Two related frames test return throughout a family of frames and constrain six samples to two free coefficients. | The classification concerns couplings. Physical particle identification is separate. |
| [Reciprocal return](reciprocal-return/README.md) · [arithmetic](reciprocal-return/RRDirect.lean#L115) · [either face](reciprocal-return/RRReturn.lean#L66) | The common successor and reproduction tests fix a reciprocal weight and relate it to the compact diagonal. | The comparison is internal to the recovered rows. |
| [Adjoint return](adjoint-return/README.md) · [mixed action](adjoint-return/NativeMixed.lean#L62) | The paired actions preserve both tables and distinguish the two adjoint returns. | There is no identification here with classical zeta zeros. |
| [Internal abc](abc-internal/README.md) · [three images](abc-internal/Conclusion.lean#L85) | A common test recovers the radical. Each fixed cutoff has a witness. | One witness for all cutoffs remains open. |
| [Divisors and prime norms](odd-perfect-landau/README.md) · [joint statement](odd-perfect-landau/Conclusion.lean#L252) | Divisor tests constrain odd candidates and first encounters give equivalent prime norm questions. | Excluding all odd perfect candidates and proving unbounded prime norms remain open. |

## How to check the evidence

Run these **saved checks** from this directory. They inspect recorded proof information without launching Lean. The last command uses the historical selection Git object, as explained in the [return verification notes](verification/datum-return/README.md#verification).

```sh
python3 -B arrow-of-time/check.py --review
python3 -B particle-return/check.py
python3 -B abc-internal/check.py
python3 -B odd-perfect-landau/check.py
python3 -B verification/datum-return/check_returns.py
```

For **kernel replay**, run the appropriate command with `--replay` instead of `--review`, or add `--replay` to a command with no flag. Check each package's compiler and archive requirements first. Run one replay at a time. The particle package [locally replays the implications](particle-return/README.md#verification) and links its historical witness separately. [Arrow of time](arrow-of-time/README.md#check-the-proofs) replays its five general results first and then includes all five closed examples.

An empty axiom report concerns Lean declarations. The proofs remain checked in Lean type theory. The general arguments and the model used to demonstrate existence have different dependencies. In particular, the Arrow examples use native naturals while its general arguments do not.
