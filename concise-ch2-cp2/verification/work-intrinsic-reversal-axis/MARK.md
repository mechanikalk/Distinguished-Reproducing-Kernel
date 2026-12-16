# What one recovered spread row selects

[Order criterion](AngularOrder.lean#L82) · [Main theorem](AngularMark.lean#L48) · [Uniqueness](AngularSelection.lean#L24) · [Existence and obstruction](AngularSelection.lean#L43) · [Statements](mark-propositions.md) · [Kernel inventory](mark-audit.json)

## Result

Let \(A\) be a finite sum of evaluations on the chart with norm weights and let \(U\) be any scalar observation. Write \(L(f)=A(f\circ U)\). Assume the [angular cubic product identity](../work-intrinsic-six-phase/SixAngular.lean#L13) for \(L\). It fixes \(L(1)=4\). No support size or pointwise unit condition on \(U\) is imposed.

On the unit directions write \(T(z)\) for the [incidence spread](../work-native-rechart/NativeRechartMeasure.lean#L38) between the original mark \(e=(1,0)\) and \((z^2,0)\). The square identifies the two lifts \(z\) and \(-z\). We prove that
\[
 T(z) = (z+z^\dagger)^2/4,\qquad Q(z) = 1-T(z).
\]
Here \(Q(z)\) denotes the corresponding quadrance. [axial_projective](AngularMetric.lean#L61) proves uniqueness of both outputs on squared unit axes by the existing row relations. [mark_reading](AngularSelection.lean#L17) constructs a reading. Values off the unit directions play no role.

[mark_bound](AngularOrder.lean#L42) proves the direction \(L(T^2)\preceq L(T)\) in the incidence order [NormBelow](../work-native-unit-projection/NativeUnitOrder.lean). The pointwise gap is a represented norm,
\[
 T(z)-T(z)^2 = N\!\left(\frac{z^2-(z^\dagger)^2}{4}\right),\qquad N(w)=ww^\dagger.
\]
[mark_mass](AngularOrder.lean#L63) proves \(L(T)=2\), including when the mark was never stipulated to be a sample. [no_decrease_iff](AngularOrder.lean) shows that requiring the reverse inequality on this one quantity forces the equation
\[
 L(T^2) = L(T)
\]
by antisymmetry. Composition through the samples gives back the original diagonal multiplied by its row total. Indeed \(T(1)=1\), the row is symmetric, and its total is \(2\). Equivalently the weighted overlap of spread and quadrance is zero. This is a proposed constraint on how comparisons reproduce. Ordinary exact cubic return has not supplied it.

[mark_rule](AngularMark.lean#L48) proves this equation equivalent to the existence of \(i\) with \(i^2=-1\), \(i^\dagger=-i\), and compatible multiplication by \(i\) on directions, such that **for every** \(f:F\to F\),
\[
 L(f)=f(1)+f(-1)+f(i)+f(-i).
\]
The proof recovers the four directions and their aggregate weights. A list representing the sum can contain repetitions and terms of weight zero. [mark_unique](AngularSelection.lean#L24) compares any two such constructions over the same field and proves equality of all these averages. It does not identify the observation functions, the entire state or the ambient field.

## Why the equality is restrictive

1. [unit_error](AngularUnit.lean#L81) recovers the first two moments of \(zz^\dagger\) from cubic products. The average of the squared norm error vanishes. [unit_support](AngularOne.lean#L24) uses positivity and anisotropy to obtain \(zz^\dagger=1\) on the live support.
2. Put \(C(x,z)=(x^\dagger z+xz^\dagger)^2\). This is the only new definition in this extension. It is four times the recovered spread for squared unit inputs. [projection_defect](AngularDefect.lean#L13) expresses the diagonal error by the norm of \(z^4-x^4\). At \(x=1\) the test forces \(z^4=1\) at each live direction.
3. The first three moments prevent missing directions. [one_diagonal](AngularOne.lean#L35) even establishes membership of the reference direction. [whole_average](AngularOne.lean#L56) proves equality on all scalar readings. For arbitrary signed weights [row_diagonal_iff](AngularRowReturn.lean#L47) uses every sampled diagonal.
4. The actual [operators](AngularReadPair.lean#L33) are the boost along \(v\) and the compact generator along \(iv\). Their adjoint signs are respectively positive and negative for the positive form. Both signs reverse for the signed form. Mixed products agree and both charts retain their comparisons.

## What can be written during reproduction

Under the sampled angular law on unit directions, the following tests each characterize the same cubic adjoint closure on that support. They have separate Lean proofs.

* [A retained coordinate](AngularRetain.lean#L65). For any locally decided old/new partition with both parts inhabited, a pair of cubics reads \((1,z)\) on the retained part and \((0,0)\) on the other part. Mere addition of new points does not entail that the two readings are cubic.
* [An opposite pair](AngularRetain.lean#L107). One nonconstant cubic Boolean reading takes the same value on the two lifts of one sampled direction. The opposite lift need not already appear in the support.
* [Reversed probes](AngularProbesForward.lean#L118). At two opposite nonzero axial probes the reversed compact rows are scalar combinations of four forward columns. [One reversed row](AngularProbes.lean#L114) suffices when the sample is closed under negation.
* [Decidable predicates](AngularReadAdjoint.lean). Each predicate locally decided on the samples has a cubic indicator. This differs from recording the proof of a conditional theorem in a solution.

## Scope and verification

The general results use the previously specified [field laws](../work-field-witness/ClaudeField.lean#L10), including an involution, decidable equality in Prop, anisotropy and closure of sums of two norms. [mark_model](AngularSelection.lean#L70) proves unconditional existence on the countable complex construction. [mark_fails](AngularSelection.lean#L80) supplies a positive example satisfying the earlier signed comparison and angular laws for which every allowed reading fails the new equation. [strict_loss](AngularOrder.lean#L99) proves strict decrease in the native order. Its positive angular sum and the full chart average inside [Separation](../work-intrinsic-six-phase/SixCounter.lean) are separate witnesses. Identification of those two sampling procedures is not assumed. No exhaustive family classification is used.

The [replay log](mark-replay.log) refers to the current combined build. The 15 modules following AngularRead contribute 67 theorems and one definition. The index also includes the earlier 34 modules. It lists the type of every theorem as elaborated by Lean, including typeclass arguments.

Run from this directory with the pinned predecessor packages available. The source archive is an extension of this checkout and needs those siblings under `verification`.

```sh
python3 -B run_mark.py --inventory
python3 -B run_mark.py --save
python3 -B mark_inventory.py
```

The first command lists statements. The second elaborates all 49 local modules from source and replays their proof closure in an initially empty kernel environment with trust level zero. It rejects an intentionally corrupted proof. It checks verified-bit and first-step and radial fixed-state membership for proof statements with their hypotheses. The third command checks the saved inventory and renders the statement index. The counts concern this combined extension. A whole-project audit and the derivation of the spread equality from the primitive datum remain separate questions.
