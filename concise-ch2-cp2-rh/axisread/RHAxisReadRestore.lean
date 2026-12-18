import RHAxisReadOne


set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Starting with either single output F, read back the normalized
    relation and the entire unit row. Quantifying over the constant
    rows of F then recovers both graphs, with no chosen mark. -/
theorem axisread_restore (s : rax_solution Q e K L) (ee : Q e e) :
    ∀ F : X → X → X → Prop, F = K ∨ F = L →
    let T := ContactLevel (Links F)
    Equivalent Q T ∧
    (∀ i, (∃ r, ∀ y, F r y i) ↔ Contact.Row Q e i) ∧
    (∀ x y z, K x y z ↔ ∃ i r, (∀ t, F r t i) ∧ PathCompact T i x y z) ∧
    (∀ x y z, L x y z ↔ ∃ i r, (∀ t, F r t i) ∧ PathPartner T i x y z) ∧
    (∀ x k t, T k t ↔ ∃ o d z, Origin T o ∧
      PairLink T x k d o ∧ PairLink T d o x z ∧ T t z ∧
      (T z z → (Contact.A T z x → Origin T x ∨ ∃ H G i, Contact.Paired T H G ∧ H z i ∧ T i x) ∧
      ∃ u v, Contact.A T z u ∧ Contact.Match T u z z v ∧
        ∀ H G, Contact.Paired T H G → ∀ i j, H z i → G x j → Contact.Match T i j v u)) := by
  intro F side T
  have pair : rax_solution (Links F) e K L :=
    side.elim (fun h => h.symm ▸ (hs_both_inputs s).1) (fun h => h.symm ▸ (hs_both_inputs s).2)
  obtain ⟨loop,sol⟩ := axisread_level pair
  have levels : Equivalent Q T := fun x y =>
    (unitrow_readback s ee x y).trans (unitrow_readback sol loop x y).symm
  have unit (i : X) : (∃ r, ∀ y, F r y i) ↔ Contact.Row Q e i := by
    rcases side with h|h
    · rw [h]
      exact (hs_common_unit s).1
    rw [h]
    exact (hs_common_unit s).2
  have run (i : X) (r : X) (hit : ∀ t, F r t i) : rax_solution T i K L :=
    hs_rebase_solution sol (fun t =>
      (levels e t).symm.trans (((unit i).mp ⟨r,hit⟩ t).trans (levels i t)))
  obtain ⟨r,hit⟩ := (unit e).mpr am_refl
  refine ⟨levels,unit,?_,?_,(axisread_criterion.mp ⟨e,K,L,loop,sol⟩).2⟩
  · intro x y z
    exact ⟨fun out => ⟨e,r,hit,((incidence_equation sol).2.2.1 x y z).mp out⟩,
      fun ⟨i,a,h,p⟩ => ((incidence_equation (run i a h)).2.2.1 x y z).mpr p⟩
  intro x y z
  exact ⟨fun out => ⟨e,r,hit,((incidence_equation sol).2.2.2 x y z).mp out⟩,
    fun ⟨i,a,h,p⟩ => ((incidence_equation (run i a h)).2.2.2 x y z).mpr p⟩

#print axioms axisread_restore
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
