import RHPolarSelection

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q : X → X → Prop} {e : X} {K L : X → X → X → Prop}

/-- The cell reading in polar_select, before the cubic is applied. -/
def bit_value (Q : X → X → Prop) (e x y a : X) : Prop :=
  Contact.A Q e a ∧ ∀ R, SameViews Q R → (R y x ↔ R e a)

/-- Transposing the inputs pairs two output names. -/
def bit_star (P : X → X → X → Prop) (a b : X) : Prop :=
  ∃ x y, P x y a ∧ P y x b

/-- A self-reading point which returns every self-reading point. -/
def bit_unit (P : X → X → X → Prop) (i : X) : Prop :=
  P i i i ∧ ∀ a, P a a a → P a i a

/-- Detect the unit level without a distinguished constant. -/
def bit_contact (P : X → X → X → Prop) (x y : X) : Prop :=
  ∃ i, P x y i ∧ bit_unit P i

theorem bit_read (sol : rax_solution Q e K L) (ee : Q e e) :
    ∃ o, Origin Q o ∧
      (∀ x y a, bit_value Q e x y a ↔ ap_value Q e o x y a) ∧
      (∀ i, bit_unit (bit_value Q e) i ↔ SameRow Q i e) ∧
      (∀ x y, bit_contact (bit_value Q e) x y ↔ Q x y) ∧
      (∀ a b, bit_star (bit_value Q e) a b ↔ am_star Q e o a b) := by
  obtain ⟨o,_,_,_,_,w,_⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have run := (contact_directions sol ee).2.2.1
  have read (x y a : X) : bit_value Q e x y a ↔ ap_value Q e o x y a := by
    apply Iff.trans _ (raw_pair ee run w y x a)
    exact ⟨fun h => raw_of_match w.1 ee run h.1 ((views_match w.1).mpr h.2),
      fun h => ⟨h.1,(views_match w.1).mp h.2.1⟩⟩
  have pe := (read e e e).mpr (ap_scalar w am_unit)
  have unit (i : X) : bit_unit (bit_value Q e) i ↔ SameRow Q i e := by
    constructor
    · intro h
      have ei := (ap_contact ((read e i e).mp (h.2 e pe))).mpr ee
      exact h.1.1.resolve_right (fun no => no ⟨e,ee,w.1 _ _ ei⟩)
    intro same
    have ei := am_rev same
    refine ⟨(read i i i).mpr (ap_compat w ((read e e e).mp pe) ei ei ei),?_⟩
    intro a h
    exact (read a i a).mpr (ap_compat w (ap_scalar w (frame_direction.mp h.1)) am_refl ei am_refl)
  refine ⟨o,ra_origin w,read,unit,?_,?_⟩
  · intro x y
    constructor
    · rintro ⟨i,xy,hi⟩
      exact (ap_contact ((read x y i).mp xy)).mpr (((unit i).mp hi e).mpr ee)
    intro hit
    obtain ⟨i,xy,_⟩ := ap_total w x y
    have same := (frame_direction.mpr xy.1).resolve_right
      (fun no => no ⟨e,ee,(ap_contact xy).mp hit⟩)
    exact ⟨i,(read x y i).mpr xy,(unit i).mpr same⟩
  intro a b
  constructor
  · rintro ⟨x,y,h,k⟩
    have xy := (read x y a).mp h
    obtain ⟨_,_,s,_⟩ := am_star_total w xy.1
    exact am_star_move w s am_refl (ap_unique w (ap_swap w xy s) ((read y x b).mp k))
  intro s
  have h := ap_scalar w (am_star_axis w s)
  exact ⟨a,e,(read a e a).mpr h,(read e a b).mpr (ap_swap w h s)⟩

#print axioms bit_value
#print axioms bit_star
#print axioms bit_unit
#print axioms bit_contact
#print axioms bit_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
