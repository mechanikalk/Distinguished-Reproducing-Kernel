import RHActTests

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B R S N T : X → X → Prop}
variable {U V : X → X → X → Prop}


/-- Input independence detects a zero cell directly from an
    action. No mark, output label or origin is needed for the test. -/
theorem act_flat (s : rax_solution Q e K L) :
    let flat (F : X → X → X → X → Prop) (x y : X) := ∀ p q z, F x y p z ↔ F x y q z
    Equivalent (Links K) (flat (CellAction Q (CalFirst (Contact.Agree Q)))) ∧
    Equivalent (Links L) (flat (CellAction Q (CalSecond (Contact.Agree Q)))) := by
  intro flat
  obtain ⟨o,_,_,_,_,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  have test (F : X → X → X → X → Prop) (x y : X)
      (blank : ∀ z, F x y o z ↔ Origin Q z) :
      (∀ p z, F x y p z ↔ Origin Q z) ↔ flat F x y :=
    ⟨fun v p q z => (v p z).trans (v q z).symm,
      fun v p z => (v p o z).trans (blank z)⟩
  exact ⟨fun x y => (act_links s x y).1.trans
      (test _ x y (fun z => (act_blank s x y o z (ra_origin w)).1)),
    fun x y => (act_links s x y).2.trans
      (test _ x y (fun z => (act_blank s x y o z (ra_origin w)).2))⟩

/-- Sharing just one of the two contact relations suffices to put
    the competing solutions on a common input. Their marks may differ. -/
theorem act_overlap (s : rax_solution Q e K L) (t : rax_solution R i U V)
    (shared : Equivalent (Links K) (Links U) ∨ Equivalent (Links L) (Links V)) :
    Equivalent (Links K) (Links U) ∧ Equivalent (Links L) (Links V) := by
  rcases shared with a|b
  · exact act_same_links ((hs_input_faces s).mpr (.inl (fun _ _ => Iff.rfl)))
      ((hs_input_faces t).mpr (.inl a))
  exact act_same_links ((hs_input_faces s).mpr (.inr (fun _ _ => Iff.rfl)))
    ((hs_input_faces t).mpr (.inr b))

/-- Either pattern of constant cells determines the full response
    on both sides among admitted inputs, even at different marks. -/
theorem act_pattern (s : rax_solution Q e K L) (t : rax_solution R i U V) :
    let flat (F : X → X → X → X → Prop) (x y : X) := ∀ p q z, F x y p z ↔ F x y q z
    (Equivalent (flat (CellAction Q (CalFirst (Contact.Agree Q)))) (flat (CellAction R (CalFirst (Contact.Agree R)))) ∨
      Equivalent (flat (CellAction Q (CalSecond (Contact.Agree Q)))) (flat (CellAction R (CalSecond (Contact.Agree R))))) ↔
    (Equivalent R (flat (CellAction Q (CalFirst (Contact.Agree Q)))) ∨
      Equivalent R (flat (CellAction Q (CalSecond (Contact.Agree Q))))) := by
  intro flat
  obtain ⟨c,b⟩ := act_flat s
  obtain ⟨d,a⟩ := act_flat t
  constructor
  · intro share
    have both := act_overlap s t (share.imp
      (fun h x y => (c x y).trans ((h x y).trans (d x y).symm))
      (fun h x y => (b x y).trans ((h x y).trans (a x y).symm)))
    exact ((hs_input_faces t).mp t).imp
      (fun h x y => (h x y).trans ((both.1 x y).symm.trans (c x y)))
      (fun h x y => (h x y).trans ((both.2 x y).symm.trans (b x y)))
  intro side
  have u : rax_solution R e K L := (hs_input_faces s).mpr (side.imp
    (fun h x y => (h x y).trans (c x y).symm)
    (fun h x y => (h x y).trans (b x y).symm))
  exact .inl (fun x y => (c x y).symm.trans
    (((act_same_links u t).1 x y).trans (d x y)))

#print axioms act_flat
#print axioms act_overlap
#print axioms act_pattern
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
