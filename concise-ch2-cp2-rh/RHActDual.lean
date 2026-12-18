import RHActCubic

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


/-- Either both opposed cells are zero, or they are exact inverse
    relations on all the original points. This statement contains
    neither scalar arithmetic nor a chosen axis in its conclusion. -/
theorem act_dual (s : rax_solution Q e K L) :
    ∀ x n y o, Origin Q o → IntrinsicSum Q x n o →
    ((∀ p z, CellAction Q (CalFirst (Contact.Agree Q)) x y p z ↔ Origin Q z) ∧
      (∀ p z, CellAction Q (CalSecond (Contact.Agree Q)) n y p z ↔ Origin Q z)) ∨
    (¬ (∀ p z, CellAction Q (CalFirst (Contact.Agree Q)) x y p z ↔ Origin Q z) ∧
      ¬ (∀ p z, CellAction Q (CalSecond (Contact.Agree Q)) n y p z ↔ Origin Q z) ∧
      ∀ p z, CellAction Q (CalFirst (Contact.Agree Q)) x y p z ↔ CellAction Q (CalSecond (Contact.Agree Q)) n y z p) := by
  obtain ⟨u,_,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
  intro x n y o zo xn
  have neg := (ag_rows w am_refl am_refl ((am_is_zero w).mp zo)).mp xn
  obtain ⟨r,xr,_⟩ := ap_total w x y
  obtain ⟨c,shift,ax⟩ := ac_shift_total w xr.1
  obtain ⟨first,other⟩ := act_cubic_at w k l neg xr shift
  rcases other with ⟨co,all⟩|⟨live,inv⟩
  · refine .inl ⟨fun p z => (first p z).trans ?_,all⟩
    exact ⟨fun h => (am_is_zero w).mpr ((am_zero w h).mpr (.inl co)),
      fun z => .inl ⟨co,(am_is_zero w).mp z⟩⟩
  have ce := am_one_right w ax
  refine .inr ⟨?_,?_,fun p z => (first p z).trans (inv z p).symm⟩
  · intro all
    exact live ((am_is_zero w).mp ((all e c).mp ((first e c).mpr ce)))
  intro all
  exact am_one_live w ((am_is_zero w).mp ((all c e).mp ((inv c e).mpr ce)))

/-- The compact action alone recovers its partner by reversing
    the opposed cell off the pole. This gives a test for every
    marked solution using one action. -/
theorem act_single (s : rax_solution Q e K L) :
    let C := CellAction Q (CalFirst (Contact.Agree Q))
    let B := fun x y p z => ∃ o n, Origin Q o ∧ IntrinsicSum Q x n o ∧
      (((∀ t r, C n y t r ↔ Origin Q r) ∧ Origin Q z) ∨
       (¬ (∀ t r, C n y t r ↔ Origin Q r) ∧ C n y z p))
    (∀ x y p z, B x y p z ↔ CellAction Q (CalSecond (Contact.Agree Q)) x y p z) ∧
    ∀ i U V, rax_solution Q i U V ↔
      (∀ p z, B i i p z ↔ Origin Q z) ∧
      (∀ x y a, U x y a ↔ C x y i a) ∧ (∀ x y a, V x y a ↔ B x y i a) := by
  intro C B
  obtain ⟨o,_,_,_,_,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  have eq (x y p z : X) : B x y p z ↔ CellAction Q (CalSecond (Contact.Agree Q)) x y p z := by
    have test {n b : X} (zero : Origin Q b) (neg : IntrinsicSum Q x n b) :=
      act_dual s n x y b zero (an_swap w neg)
    constructor
    · rintro ⟨b,n,zero,neg,h⟩
      rcases test zero neg with ⟨all,back⟩|⟨live,_,inv⟩
      · exact (back p z).mpr (h.resolve_right (fun q => q.1 all)).2
      exact (inv z p).mp (h.resolve_left (fun q => live q.1)).2
    intro h
    obtain ⟨n,neg,_⟩ := (an_group w).inverse x
    refine ⟨o,n,ra_origin w,neg,?_⟩
    rcases test (ra_origin w) neg with ⟨all,back⟩|⟨live,_,inv⟩
    · exact .inl ⟨all,(back p z).mp h⟩
    exact .inr ⟨live,(inv z p).mpr h⟩
  refine ⟨eq,?_⟩
  intro i U V
  apply (act_all s i U V).trans
  exact and_congr
    ⟨fun h p z => (eq i i p z).trans (h p z),
      fun h p z => (eq i i p z).symm.trans (h p z)⟩
    (and_congr Iff.rfl
      ⟨fun h x y a => (h x y a).trans (eq x y i a).symm,
        fun h x y a => (h x y a).trans (eq x y i a)⟩)

#print axioms act_dual
#print axioms act_single
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
