# Arrow of time

Can the order of two stages be read after their step numbers are hidden? For stages generated from the same unit by paired evaluation, **one new answer is enough**. If the second stage answers a test the first cannot answer, the second is later. Every next stage has such a test.

The title refers to this intrinsic order. The results concern the specified history. They leave open whether the datum singles out this history as physical evolution or fixes a clock.

## Two results from the same input

| Question | General theorem | Closed example |
| --- | --- | --- |
| Which stage came later? | [Order and growth](ThermalFeedbackComparison.lean#L91-L125) | [Distinct feedback outputs](ThermalFeedbackComparison.lean#L172) |
| What can the relationships recover? | [Reconstruction](ThermalReconstruction.lean#L298-L340) | [Recovered kernels](ThermalReconstruction.lean#L392) |

Both statements begin with the three clauses of [polar_select](../particle-return/proof/InternalSelection.lean#L5770). They establish the existence of a unit and apply at every self-related point. The intermediate lemmas take already derived geometric data as arguments. Neither main theorem asks for a field, a clock, a kernel, a growth law or a distinguished point as an additional input.

### Order without a stage number

Given a collection $U$, take the compact comparisons between its rows. [Match](ArrowMeasurements.lean#L296) the compact diagonal of each row to every partner row in the open ball with that diagonal. Include the partner comparisons between all these matches. Their union is [the operation $F(U)$](ArrowPaired.lean#L285). It has no clause inserting the old collection.

[PairedAfter](ArrowPaired.lean#L345) starts with the unit row and iterates this operation. For these stages, [retention](ArrowPaired.lean#L388) and [a fresh row](ArrowPaired.lean#L401) are proved. The [comparison](ThermalFeedbackComparison.lean#L53) gives an exact test on any two generated stages $U,V$.

$$
(\exists z,\ z\in V\land z\notin U)
\iff F(U)\subseteq V
\iff \text{some test has an answer in }V\text{ and none in }U.
$$

The test uses [LabelMate](ArrowHistory.lean#L115), a relation expressed through the two tables. The next stage is the least generated stage with a new row. The [union of all stages](ArrowPaired.lean#L671) is the [least nonempty fixed collection](ArrowPaired.lean#L430).

If the current peak squared radius is $r$, the two faces give the same peak output $d=(1+r)^3$. The next peak squared radius is $d^2$. Feeding $d$ into the unit column and onto the diagonal gives [distinct outputs](ThermalFeedbackComparison.lean#L22). For example, at $r=1$ the new peak output is $8$. The next unit-column value is $729$, while the diagonal gives $274625$. These decimal values illustrate the internal equations.

### Recovery without names

Let $H$ be the union of reached rows. Keep only [the relation](ThermalReconstruction.lean#L20)

$$
T(x,y,z)\iff z\in H\ \land\ \forall U,\ (x\in U\land y\in U)\Rightarrow z\in F(U).
$$

Both inputs range over **all original positions**. Only reached outputs are retained. [Every output has at most two sources](ThermalReconstruction.lean#L29) in the sense that one pair suffices to force it. An output may have many such pairs. The observation forgets the emitting face, the input order and the printed names. It preserves the ability to use an output as a subsequent input.

1. [Identify the unit and blank](ThermalReconstruction.lean#L45). Unit representatives occur at every singleton. Among reached rows, the blank alone has only these common outputs on its singleton.
2. A pair producing a blank detects compact contact. The recovered contact relation gives back the original binary relation and both kernel graphs, pointwise. The reconstructed relation satisfies the original three clauses.
3. [Indistinguishability](ThermalReconstruction.lean#L110) agrees exactly with equality of original rows. A [correspondence preserving and reflecting the triples](ThermalReconstruction.lean#L258) carries both reconstructed tables even when there are duplicate representatives.

If inputs are also restricted to $H$, the [restricted theorem](ThermalReconstruction.lean#L155) recovers compact contact on $H$. Reconstruction of the entire ambient space from this smaller observation, or from a list of stages alone, remains open.

## Check the proofs

From the repository root run

```sh
python3 -B concise-ch2-cp2-rh/arrow-of-time/check.py
```

The [checker](check.py) uses the project's pinned Lean 4.29.1 executable, one process and a 7,500 MiB guard. Set `MODULAR_LEAN` to the matching executable if it is outside the [default location](../abc-internal/audit/runner.py). It stages the six proof sources, the existing [archived foundation](../abc-internal/support/terms.gz) and its [loader](../abc-internal/audit/Load.lean) in a temporary directory. No network or Lake build is needed.

The four Arrow modules contain the earlier geometry and thermodynamics declarations used by the two results. Their sources come from the compact development, [the return arithmetic](../../concise-ch2-cp2/verification/work-intrinsic-return-row-order) and the [thermodynamics development at 64f7a1f61](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/tree/64f7a1f6195fc3f0bc9d03019079cecaf38140c9/concise-ch2-cp2-rh/thermodynamics). The shared archive was already present at `f9042a371`. No abc theorem is imported.

[Replay](audit/Replay.lean) checks the input binders against the locked selection, checks all local declarations are reached, and replays the general results in an empty environment at zero trust. A second replay includes the closed examples, which use the earlier constructive field model and Lean naturals. The general arguments use neither. Both replays depend on Lean's type theory and kernel. The audit tools are outside the mathematical dependency closure.
