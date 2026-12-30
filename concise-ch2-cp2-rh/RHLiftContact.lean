import RHLiftSquare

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


/-- Unit detection at an arbitrary contact. A motion fixing the first
    input fixes the unit, and conversely. No reading at that cell was given. -/
theorem lift_contact (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (off : ¬ ∀ t, Contact.A Q e t) (run : Contact.Reproduce Q e) :
    Q x y ↔ Contact.Match Q x y e e := by
  refine ⟨?_,fun m => (m Eq Eq (repeat_paired.mpr (sc_refl Q)) x e rfl rfl).mpr loop⟩
  intro xy H G h i j xi ej
  have p := repeat_paired.mp h
  constructor
  · intro iy
    have fix := ge_touch (p.1.aligned xi) xy iy
    rcases pmv_spread sym (pmv_of p) ej with row|sep
    · exact (row e).mp loop
    have xe := rw_align (sep x i xi fix)
    obtain ⟨_,_,q,ax⟩ := (contact_reach sym loop run (total_aligned_flip xe)).resolve_left
      (fun z => z y xy)
    have offx : ¬ ∀ t, Contact.A Q x t := fun all => off fun t =>
      frame_direction.mpr (total_aligned_flip ((q.1.2.2 ax t).mpr
        (total_aligned_flip (frame_direction.mp (all t)))))
    obtain ⟨_,r',sat⟩ := ge_saturate p
    have row := repeat_fixed sym offx (pmv_of r') (sat _ _ _ xi (am_rev fix))
      (sat _ _ _ ej am_refl) (rb_shift_back q).1 ax
    exact (row e).mp loop
  intro je
  have fix := ge_touch (total_aligned_flip (p.1.aligned ej)) je loop
  exact (contact_fixed sym loop off run p ej fix xi y).mp xy

/-- Given a single successful test, pull the second argument back
    through its partner. This constructs an actual answer. -/
theorem lift_detect (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (off : ¬ ∀ t, Contact.A Q e t) (run : Contact.Reproduce Q e)
    (p : sc_pair Q H G) (xi : H x i) (iy : Q i y) :
    ∃ a, RawRead Q e x y a := by
  obtain ⟨b,by'⟩ := p.2.1.2.1 y
  obtain ⟨c,ec⟩ := p.2.1.1 e
  have m := (lift_contact sym loop off run).mp ((p.2.2 xi by').mpr iy)
  exact ⟨c,frame_direction.mpr ((p.2.1.2.2 ec e).mp am_unit),
    raw_second m (rb_shift_back p) by' ec,.inr ⟨_,_,i,repeat_paired.mpr p,xi,iy⟩⟩

/-- If the second input misses the entire direction of the first,
    every paired test misses. The blank is an actual answer. -/
theorem lift_quiet (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (miss : ∀ t, Contact.A Q x t → ¬ Q y t) : RawRead Q e x y o := by
  refine ⟨.inr (fun ⟨t,_,ot⟩ => zero t ot),?_,.inl zero⟩
  intro H G h i j xi _
  have al := (h.1.2.2 xi x).mp (.inl (fun _ => Iff.rfl))
  exact ⟨fun iy => (miss i al (sym _ _ iy)).elim,fun jo => (zero j (sym _ _ jo)).elim⟩

#print axioms lift_contact
#print axioms lift_detect
#print axioms lift_quiet
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
