import RHContactOutput

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}


/-- Tests of a proposed second table. This predicate is kept out of
    the definition of direction and is used on both sides of proofs. -/
def ContactTests (L : X → X → X → Prop) (e : X) :=
  let Q := Links L
  (∀ x y z, RecoverSecond L x y z ↔ L x y z) ∧
  (∀ {x y u v}, L x y u → L x y v → Contact.Row Q u v) ∧
  (∀ x, ∃ z, L x e z) ∧ hs_unit L e ∧ Q e e ∧ Contact.Reproduce Q e ∧
  ∃ R S f j, ContactTransport Q R S ∧ R f e ∧ R e j ∧ Q j j ∧
    (∀ x u, R x u → ∀ y, Contact.A Q y x → ¬ Q y u) ∧
    (∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y) ∧
    ∀ x, Q x e → ∃ U V a i, ContactTransport Q U V ∧
      U x a ∧ U e i ∧ Q a i ∧ ∀ t, Contact.A Q f t → ¬ Q a t

theorem contact_from_tests (h : ContactTests L e) :
    rax_solution (Links L) e (RecoverFirst L) L := by
  obtain ⟨fixed,single,col,unit,loop,run,_,_,f,_,tr,fe,ej,jj,quiet,both,place⟩ := h
  have off : ¬ ∀ y, Contact.A (Links L) e y := fun all => quiet f e fe e (all f) loop
  have rot := contact_perp contact_sym loop off run tr ej jj quiet
  exact contact_output fixed single unit loop rot fe run both col place

/-- At any perpendicular representative, the two readings separate
    rows. The axis of the recovered chart need not use this name. -/
theorem contact_joint (w : rw_marked Q e o a M D P) (loop : Q e e)
    (rot : hs_perp_motion Q R) (fe : R f e) :
    ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y := by
  have nf : ¬ Origin Q f := fun z => (rot.1.origin fe).mp z e loop
  have af := (rsl_reverse_line w f).mp (fun t et => hs_perp_line rot fe (rw_align et))
  obtain ⟨_,_,p,h⟩ := rsl_orbit w (rsl_nf w) nf af
  intro x y ex fx
  exact av_separate w ((frame_directional w.1).mp ex)
    (rsl_read w.1 (rb_shift_back p) h ((frame_directional w.1).mp fx))

theorem contact_tests (s : rax_solution Q e K L) : ContactTests L e := by
  have pos := (hs_both_inputs s).2
  have loop := (hs_face_order s).2
  obtain ⟨o,_,_,_,_,w,_,l⟩ := au_criterion.mp (rax_solution_iff.mp pos)
  obtain ⟨R,rot,_⟩ := hs_perp_exists w
  obtain ⟨f,fe⟩ := rot.1.right e
  obtain ⟨j,ej⟩ := rot.1.left e
  have run := ((repeat_support loop).mp ⟨K,L,pos⟩).1
  refine ⟨(calibration_one s (.inr rfl)).2,?_,?_,(hs_common_unit pos).2.mpr am_refl,
    loop,run,R,R,f,j,contact_transport rot.1,fe,ej,(rot.1.edge ej ej).mp loop,
    fun x u h y a => rot.2 x u h y (frame_direction.mp a),contact_joint w loop rot fe,?_⟩
  · intro x y u v h g
    exact ac_partner_unique w ((l _ _ _).mp h) ((l _ _ _).mp g)
  · intro x
    obtain ⟨z,h,_⟩ := (ac_total w x e).2
    exact ⟨z,(l _ _ _).mpr h⟩
  intro x xe
  obtain ⟨a,V,d,xa,ea⟩ := rs_turns w (ra_origin w) x
  obtain ⟨i,ei⟩ := d.left e
  have nf : ¬ Origin (Links L) f := fun z => (rot.1.origin fe).mp z e loop
  have off := ge_off w.1 nf (fun t et => hs_perp_line rot fe (rw_align et))
  have quiet := hs_axis_quiet w.1 rot fe (ra_origin w)
    (hs_closure_axes (ra_origin w) w.1 (repeat_closure w.1 loop run)) off ea
  refine ⟨V,V,a,i,contact_transport d,xa,ei,(d.edge xa ei).mp xe,?_⟩
  intro t ft at'
  obtain ⟨u,fu,au⟩ := rw_hit w.1 (rw_line.mpr (frame_direction.mp ft)) at'
  exact quiet u fu au

/-- Neither the starting relation nor the other table needs to be
    specified. For the converse, the other table is computed from L. -/
theorem contact_criterion :
    (∃ Q K, rax_solution Q e K L) ↔ ContactTests L e := by
  constructor
  · rintro ⟨_,_,s⟩
    exact contact_tests s
  exact fun h => ⟨_,_,contact_from_tests h⟩

#print axioms ContactTests
#print axioms contact_from_tests
#print axioms contact_joint
#print axioms contact_tests
#print axioms contact_criterion
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
