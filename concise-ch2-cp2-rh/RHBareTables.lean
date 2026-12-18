import RHBareRecovery
import RHActClosure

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


/-- Compare with the earlier framed area operation only after
    proving the formula and recovery directly from contacts. -/
theorem bare_compare (s : rax_solution Q e K L) :
    ∀ x y p z, ContactArea (ContactLevel Q) x y p z ↔ AreaResponse Q x y p z := by
  obtain ⟨o,_,_,_,_,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  obtain ⟨b,blank,_,eq⟩ := act_formula s
  have v := rw_across (dc_rows w.1) am_refl (am_rev ((am_is_zero w).mp blank)) am_refl w
  intro x y p z
  obtain ⟨n,neg,_⟩ := (an_group v).inverse x
  obtain ⟨r,c,xr,rc⟩ := (bare_formula v).2.2.1 x y
  exact ((bare_formula v).2.2.2 x y r c xr rc p z).trans
    ((eq x y n r c neg xr rc).1 p z).symm

/-- Read both original tables using only the contact operation,
    opposition and reversal. This includes every choice of unit. -/
theorem bare_tables (h : Concise.ContactInput.datum Q) :
    let C := ContactArea (ContactLevel Q)
    let B := fun x y p z => ∃ o n, Origin Q o ∧ IntrinsicSum Q x n o ∧
      (((∀ t r, C n y t r ↔ Origin Q r) ∧ Origin Q z) ∨
       (¬ (∀ t r, C n y t r ↔ Origin Q r) ∧ C n y z p))
    (∃ i U V, rax_solution Q i U V ∧ DistinctAxis Q i) ∧
    ∀ i U V, rax_solution Q i U V ↔
      (∀ p z, B i i p z ↔ Origin Q z) ∧
      (∀ x y a, U x y a ↔ C x y i a) ∧ (∀ x y a, V x y a ↔ B x y i a) := by
  intro C B
  obtain ⟨e,K,L,s,pin⟩ := hs_exact_criterion.mp h
  have eq := bare_compare s
  let A := AreaResponse Q
  let H := fun x y p z => ∃ o n, Origin Q o ∧ IntrinsicSum Q x n o ∧
      (((∀ t r, A n y t r ↔ Origin Q r) ∧ Origin Q z) ∨
       (¬ (∀ t r, A n y t r ↔ Origin Q r) ∧ A n y z p))
  have inv (x y p z : X) : B x y p z ↔ H x y p z := by
    refine exists_congr (fun _ => exists_congr (fun n => and_congr Iff.rfl
      (and_congr Iff.rfl ?_)))
    have vanish : (∀ t r, C n y t r ↔ Origin Q r) ↔
        (∀ t r, A n y t r ↔ Origin Q r) :=
      ⟨fun a t r => (eq n y t r).symm.trans (a t r),
        fun a t r => (eq n y t r).trans (a t r)⟩
    exact or_congr (and_congr vanish Iff.rfl)
      (and_congr (not_congr vanish) (eq n y z p))
  refine ⟨⟨e,K,L,s,pin⟩,?_⟩
  intro i U V
  apply ((act_geometry s).2.2 i U V).trans
  exact and_congr
    ⟨fun a p z => (inv i i p z).trans (a p z),
      fun a p z => (inv i i p z).symm.trans (a p z)⟩
    (and_congr
      ⟨fun a x y z => (a x y z).trans (eq x y i z).symm,
        fun a x y z => (a x y z).trans (eq x y i z)⟩
      ⟨fun a x y z => (a x y z).trans (inv x y i z).symm,
        fun a x y z => (a x y z).trans (inv x y i z)⟩)

#print axioms bare_compare
#print axioms bare_tables
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
