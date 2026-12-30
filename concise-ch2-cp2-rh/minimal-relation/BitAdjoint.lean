import BitViews

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q D : X → X → Prop} {e : X} {K L : X → X → X → Prop}

/-- The adjoint can be read directly from the binary relation by comparing
    the two placements of the unit across all tables with its views. -/
def bit_adjoint (D : X → X → Prop) (e a b : X) : Prop :=
  Contact.A D e a ∧ Contact.A D e b ∧
    ∀ R, SameViews D R → (R a e ↔ R e b)

theorem bit_source (h : bit_from Q D) : SameViews Q D := by
  obtain ⟨e,K,L,ee,s,eq⟩ := h
  obtain ⟨_,_,_,zero⟩ := bit_zero s
  exact views_congr (bit_views s) (fun x y =>
    (((bit_levels s ee).1 x y).trans (zero x y).symm).trans (eq x y).symm)

/-- Every possible original mark is found without designating one. -/
theorem bit_marks (h : bit_from Q D) (e : X) : rw_at D e ↔ Q e e := by
  obtain ⟨valid,back⟩ := (bit_decode D Q).mp h
  obtain ⟨datum,front⟩ := (bit_encode Q D).mp h
  constructor
  · intro frame
    obtain ⟨_,_,s⟩ := un_support.mp frame
    exact (back e e).mpr ((bit_exchange s).2.mpr (bit_no_loop valid e))
  intro ee
  obtain ⟨s,_⟩ := (polar_select datum).2 e ee
  exact un_support.mpr ⟨_,_,(hs_input_faces s).mpr
    (.inl (fun x y => (front x y).trans ((bit_levels s ee).1 x y)))⟩

/-- The two direct tests use only D. Their meanings are evaluated in Q
    for comparison, at every eligible mark. -/
def bit_readback (D Q : X → X → Prop) (e : X) : Prop :=
  ∃ o, Origin Q o ∧
    (∀ x y a, bit_value D e x y a ↔ ap_value Q e o x y a) ∧
    (∀ i, bit_unit (bit_value D e) i ↔ SameRow Q i e) ∧
    (∀ x y, bit_contact (bit_value D e) x y ↔ Q x y) ∧
    (∀ a b, bit_adjoint D e a b ↔ bit_star (bit_value D e) a b) ∧
    (∀ a b, bit_adjoint D e a b ↔ am_star Q e o a b)

theorem bit_identify (h : bit_from Q D) (ee : Q e e) : bit_readback D Q e := by
  have views := bit_source h
  have eq := bit_values views e
  obtain ⟨sol,_⟩ := (polar_select ((bit_encode Q D).mp h).1).2 e ee
  obtain ⟨o,zo,read,unit,contact,star⟩ := bit_read sol ee
  have unit' (i : X) : bit_unit (bit_value D e) i ↔ bit_unit (bit_value Q e) i :=
    ⟨fun d => ⟨(eq i i i).mpr d.1,fun a p => (eq a i a).mpr (d.2 a ((eq a a a).mp p))⟩,
     fun q => ⟨(eq i i i).mp q.1,fun a p => (eq a i a).mp (q.2 a ((eq a a a).mpr p))⟩⟩
  have swap (a b : X) : bit_star (bit_value D e) a b ↔ bit_star (bit_value Q e) a b := by
    constructor
    · rintro ⟨x,y,xy,yx⟩
      exact ⟨x,y,(eq x y a).mpr xy,(eq y x b).mpr yx⟩
    rintro ⟨x,y,xy,yx⟩
    exact ⟨x,y,(eq x y a).mp xy,(eq y x b).mp yx⟩
  have direct (a b : X) : bit_adjoint D e a b ↔ bit_star (bit_value D e) a b := by
    have self (ax : Contact.A D e a) : bit_value D e a e a := ⟨ax,fun _ _ => Iff.rfl⟩
    constructor
    · intro t
      exact ⟨a,e,self t.1,t.2⟩
    intro t
    have s := (star a b).mp ((swap a b).mp t)
    obtain ⟨_,f,_,_,_,base,_⟩ := au_criterion.mp (rax_solution_iff.mp sol)
    have w := rw_across (dc_rows base.1) (am_refl (x:=e))
      (am_rev ((am_is_zero base).mp zo)) (am_refl (x:=f)) base
    have ax : Contact.A D e a := views_axis views (frame_direction.mpr (am_star_axis w s))
    have h₀ := (read a e a).mp ((eq a e a).mpr (self ax))
    exact ⟨ax,(eq e a b).mp ((read e a b).mpr (ap_swap w h₀ s))⟩
  refine ⟨o,zo,fun x y a => (eq x y a).symm.trans (read x y a),
    fun i => (unit' i).trans (unit i),?_,direct,
    fun a b => (direct a b).trans ((swap a b).trans (star a b))⟩
  intro x y
  apply Iff.trans _ (contact x y)
  constructor
  · rintro ⟨i,v,u⟩
    exact ⟨i,(eq x y i).mpr v,(unit' i).mp u⟩
  rintro ⟨i,v,u⟩
  exact ⟨i,(eq x y i).mp v,(unit' i).mpr u⟩

#print axioms bit_adjoint
#print axioms bit_source
#print axioms bit_marks
#print axioms bit_readback
#print axioms bit_identify
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
