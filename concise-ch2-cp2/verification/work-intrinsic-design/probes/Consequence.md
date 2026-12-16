# Does adding the finite sum strengthen the first orbit condition?

On the field planes it adds no strength. [Copies](../../work-intrinsic-extensions/ExtendInput.lean#L47) supplies [one generated readout](../../work-intrinsic-extensions/ExtendInput.lean#L68). Its initial comparison already gives the loop needed for [positive reproduction](../DesignBridge.lean#L45). This uses no extension or persistence assumption for the other readouts.

Consequently any proof on these planes that deduced Extends from Copies together with the existence of such a sum could also deduce Extends from Copies alone. [The concrete example](../DesignEntry.lean#L25) fails Copies, so that implication remains open. This observation is specific to the field models. It does not assign field coordinates to an arbitrary table.

This is an additional Lean check using the saved modules. Its axiom list was empty. It is outside the two archived replay counts. Run the following from work-intrinsic-design.

```sh
sed -n '/^```lean$/,/^```$/p' probes/Consequence.md | sed '1d;$d' | sh lean.sh --stdin
```

```lean
import DesignEntry

namespace Concise.ClaudeModel.Design
open Fld
open Concise.FieldModel
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Probes (Entries)

theorem copies_already_reproduce {F : Type} [Fld F] {t : Pt F}
    (h : ExtensionTest.Copies compactPoint pe po t) :
    ∃ A : (Pt F → F) → F, Positive A ∧ AverageLaw compactPoint A ∧
      ∀ u v, A (fun z => kk u (up z) * kk (up z) v) = kk u v := by
  obtain ⟨U,_,_,read,_⟩ := ExtensionTest.pair_exists (ReflectionExamples.model_frame F).1 h
  obtain ⟨x,l,_⟩ := read.1
  exact of_loop x l

#print axioms copies_already_reproduce
end Concise.ClaudeModel.Design
```
