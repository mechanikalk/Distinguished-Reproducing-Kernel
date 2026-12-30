import RHSelfReturn
import RHRepeatUnique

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


/-- Cyclic interchange at one contact. Only an action that fixes the
    unit is being interchanged. No commutativity of motions is used. -/
theorem lift_interchange (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (off : ¬ ∀ t, Contact.A Q e t) (p : sc_pair Q H G) (q : sc_pair Q A B)
    (eu : H e u) (ui : A u i) (ej : A e j) (jb : H j b) (hit : Q i e) : Q b e := by
  have r := sc_join p q
  have ei : Aligned Q e i := r.1.aligned ⟨u,eu,ui⟩
  have fixed := ge_touch ei loop hit
  obtain ⟨c,bc⟩ := q.1.1 b
  obtain ⟨_,s',sat⟩ := ge_saturate r
  have jc := repeat_fixed sym off (pmv_of s')
    (sat e i e ⟨u,eu,ui⟩ (am_rev fixed)) (sat j c c ⟨b,jb,bc⟩ am_refl) q.1 ej
  exact (rw_pair_congr (rb_shift_back q) ej bc jc e).mp loop

/-- One step on the unit and its inverse partner already represent
    the two orders of a cell. -/
theorem lift_reverse (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (off : ¬ ∀ t, Contact.A Q e t) (p : sc_pair Q H G)
    (eu : H e u) (ve : G v e) : Contact.Match Q u e e v := by
  intro A B h i j ui ej
  have q := repeat_paired.mp h
  obtain ⟨b,jb⟩ := p.1.1 j
  exact Iff.trans ⟨lift_interchange sym loop off p q eu ui ej jb,
    lift_interchange sym loop off q p ej jb eu ui⟩ (p.2.2 jb ve).symm

/-- Reproducing the reference comparisons is exactly equality of (4)
    with the blank rows and the endpoints of repeated paired changes.
    The reverse proof uses neither a chart nor a pre-existing slide. -/
theorem lift_square (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (off : ¬ ∀ t, Contact.A Q e t) :
    Contact.Reproduce Q e ↔ ∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a := by
  constructor
  · intro run a
    constructor
    · intro ea
      rcases repeat_roots sym loop run a (frame_direction.mp ea) with z|⟨H,G,u,p,eu,ua⟩
      · exact .inl z
      exact .inr ⟨H,G,u,repeat_paired.mpr p,eu,ua⟩
    rintro (z|⟨H,G,u,p,eu,ua⟩)
    · exact .inr (fun ⟨t,_,h⟩ => z t h)
    exact (p.1.2.2 ua e).mp ((p.1.2.2 eu e).mp (.inl (fun _ => Iff.rfl)))
  intro back a ea
  rcases (back a).mp ea with z|⟨H,G,u,h,eu,ua⟩
  · exact .inl z
  have p := repeat_paired.mp h
  obtain ⟨v,ve⟩ := p.2.1.2.1 e
  have ue := lift_reverse sym loop off p eu ve
  have read := raw_second (raw_transpose sym ue) (rb_shift_back (sc_swap sym p)) ua eu
  exact .inr ⟨e,u,u,v,frame_direction.mpr ((p.1.2.2 eu e).mp am_unit),
    frame_direction.mpr ((p.2.1.2.2 ve e).mpr am_unit),raw_self,ue,read,
    _,_,e,repeat_paired.mpr (rb_shift_back p),eu,loop⟩

#print axioms lift_interchange
#print axioms lift_reverse
#print axioms lift_square
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
