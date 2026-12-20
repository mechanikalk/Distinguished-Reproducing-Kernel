import RHPolarSelection

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q R : X → X → Prop}

/-- H k d o says that k can be represented by the pair (d,o).
    The same pair must serve both sides of a reconstruction. No assumption
    on H, on projections, or on the existence of a blank is needed here. -/
theorem shared_record_iff (H : X → X → X → Prop) :
    (∀ k t, Q k t ↔ ∃ d o z, H k d o ∧ H z d o ∧ Q t z) ↔
    (∀ k t, Q k t → Q t k) ∧
    (∀ k t, Q k t → ∃ d o, H k d o) ∧
    (∀ k z d o, H k d o → H z d o → Contact.Row Q k z) := by
  constructor
  · intro ret
    have cover (k t : X) (hit : Q k t) : ∃ d o, H k d o := by
      obtain ⟨d,o,_,h,_⟩ := (ret k t).mp hit
      exact ⟨d,o,h⟩
    have sym (k t : X) (hit : Q k t) : Q t k := by
      obtain ⟨_,_,z,_,_,tz⟩ := (ret k t).mp hit
      obtain ⟨d,o,h⟩ := cover t z tz
      exact (ret t k).mpr ⟨d,o,t,h,h,hit⟩
    refine ⟨sym,cover,?_⟩
    intro k z d o hk hz t
    exact ⟨fun kt => (ret z t).mpr ⟨d,o,k,hz,hk,sym k t kt⟩,
      fun zt => (ret k t).mpr ⟨d,o,z,hk,hz,sym z t zt⟩⟩
  rintro ⟨sym,cover,same⟩ k t
  constructor
  · intro kt
    obtain ⟨d,o,h⟩ := cover k t kt
    exact ⟨d,o,k,h,h,sym k t kt⟩
  rintro ⟨d,o,z,hk,hz,tz⟩
  exact (same k z d o hk hz t).mpr (sym t z tz)

/-- Exhaust the two uses of ActiveLink in the first equality at a fixed probe. -/
theorem entry_row_match (entry : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
    ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) (x : X) :
    (∀ k t, Q k t → Q t k) ∧
    (∀ k t, Q k t → ∃ d o, Origin Q o ∧ ActiveLink Q x k d o) ∧
    (∀ k z d o, Origin Q o ∧ ActiveLink Q x k d o →
      Origin Q o ∧ ActiveLink Q x z d o → Contact.Row Q k z) := by
  apply (shared_record_iff (Q:=Q) (fun k d o => Origin Q o ∧ ActiveLink Q x k d o)).mp
  intro k t
  apply (entry x k t).trans
  constructor
  · rintro ⟨o,d,z,blank,l,r,hit⟩
    exact ⟨d,o,z,⟨blank,l⟩,⟨blank,active_rev r⟩,hit⟩
  rintro ⟨d,o,z,⟨blank,l⟩,⟨_,r⟩,hit⟩
  exact ⟨o,d,z,blank,l,active_rev r,hit⟩

/-- An exact reader at Q which respects copies of the same question has
    precisely the ReadThrough answers on tables with the same views. -/
theorem row_reader_iff (r : SameViews Q R) (E : (X → X → Prop) → X → X → Prop) :
    ((∀ x t, E Q x t ↔ R x t) ∧
     (∀ S, SameViews Q S → ∀ x y t, (∀ i, S i y ↔ Q i t) → (E S x y ↔ E Q x t))) ↔
    ∀ S, SameViews Q S → ∀ x y, E S x y ↔ ReadThrough Q R S x y := by
  constructor
  · rintro ⟨unit,copy⟩ S s x y
    obtain ⟨t,col⟩ := views_row (views_transpose (views_reverse s)) y
    exact (copy S s x y t col).trans ((unit x t).trans
      (views_through_column r (fun a => (col a).symm)).symm)
  intro eq
  have unit (x t : X) := (eq Q (views_self Q) x t).trans (views_right_unit r x t)
  exact ⟨unit,fun S s x y t col => (eq S s x y).trans
    ((views_through_column r (fun i => (col i).symm)).trans (unit x t).symm)⟩

/-- The derived table of row agreement cannot itself be fed back everywhere.
    Its diagonal is true even at a blank, whereas the blank column is empty. -/
theorem row_agreement_obstruction (hit : ∃ x y, Q x y)
    (entry : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) :
    ∃ o, Origin Q o ∧ ¬ ∃ i, ∀ t, Contact.Row Q o t ↔ Q i t := by
  obtain ⟨a,b,ab⟩ := hit
  obtain ⟨sym,cover,_⟩ := entry_row_match entry a
  obtain ⟨_,o,blank,_⟩ := cover a b ab
  refine ⟨o,blank,?_⟩
  rintro ⟨i,matchRow⟩
  exact blank i (sym i o ((matchRow o).mp (fun _ => Iff.rfl)))

theorem row_matching (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧
    (∀ x k t, Q k t → ∃ o d z, Origin Q o ∧ ActiveLink Q x k d o ∧
      ActiveLink Q d o x z ∧ Q t z ∧ Contact.Row Q k z) ∧
    (∀ x k z d o, Origin Q o → ActiveLink Q x k d o → ActiveLink Q d o x z →
      Contact.Row Q k z) ∧
    (∃ o, Origin Q o ∧ ¬ ∃ i, ∀ t, Contact.Row Q o t ↔ Q i t) ∧
    ∀ R, SameViews Q R →
      (∀ x, ∃ i, ∀ t, R x t ↔ Q i t) ∧
      ∀ E : (X → X → Prop) → X → X → Prop,
      ((∀ x t, E Q x t ↔ R x t) ∧
       (∀ S, SameViews Q S → ∀ x y t, (∀ i, S i y ↔ Q i t) → (E S x y ↔ E Q x t))) ↔
      ∀ S, SameViews Q S → ∀ x y, E S x y ↔ ReadThrough Q R S x y := by
  have same := fun x k z d o (blank : Origin Q o) (l : ActiveLink Q x k d o)
      (r : ActiveLink Q d o x z) =>
    (entry_row_match given.2.1 x).2.2 k z d o ⟨blank,l⟩ ⟨blank,active_rev r⟩
  refine ⟨(polar_select given).1,?_,same,row_agreement_obstruction given.1 given.2.1,
    fun _ r => ⟨views_row (views_reverse r),row_reader_iff r⟩⟩
  intro x k t kt
  obtain ⟨o,d,z,b,l,r,tz⟩ := (given.2.1 x k t).mp kt
  exact ⟨o,d,z,b,l,r,tz,same x k z d o b l r⟩

theorem row_matching_model :
    ∃ (X : Type) (Q : X → X → Prop) (x k t z o : X),
      Q k t ∧ Contact.Row Q k z ∧ (∃ d, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
      ∃ b, Origin Q b ∧ ¬ ∃ i, ∀ a, Contact.Row Q b a ↔ Q i a := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨_,live,_,fail,_⟩ := row_matching (polar_recover sol ee)
  obtain ⟨o,d,z,b,l,r,tz,row⟩ := live e e e ee
  exact ⟨X,Q,e,e,e,z,o,ee,row,⟨d,b,l,r,tz⟩,fail⟩

#print axioms shared_record_iff
#print axioms entry_row_match
#print axioms row_reader_iff
#print axioms row_agreement_obstruction
#print axioms row_matching
#print axioms row_matching_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
