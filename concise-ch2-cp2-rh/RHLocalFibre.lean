import RHEarlyCriterion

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

/-- Reproduction of contact as the unit reading in reverse order forces
    symmetry and calibrates the unit. The converse uses total return. -/
theorem local_unit (whole : WholeReading Q e) :
    (∀ x y, Q x y ↔ RawRead Q e y x e) ↔
      (∀ x y, Q x y → Q y x) ∧ Q e e := by
  constructor
  · intro same
    obtain ⟨_,_,_,_,eq⟩ := whole e e
    have w := (eq e).mp ⟨.inl (fun _ => Iff.rfl),raw_self⟩
    have loop : Q e e := by
      apply (same e e).mpr
      refine ⟨w.1,raw_self,?_⟩
      rcases w.2.2 with z|⟨H,G,i,p,vi,iu⟩
      · exact .inl z
      obtain ⟨j,ej⟩ := p.1.1 e
      exact .inr ⟨H,G,j,p,ej,(w.2.1 H G p i j vi ej).mp iu⟩
    exact ⟨fun x y h => (((same x y).mp h).2.1 Eq Eq
      (repeat_paired.mpr (sc_refl Q)) y e rfl rfl).mpr loop,loop⟩
  rintro ⟨sym,loop⟩ x y
  exact (Iff.intro (sym x y) (sym y x)).trans (raw_contact sym loop whole y x)

/-- Only one fibre of (5) is tested. The mark has a blank transverse
    reading. Every point with that reading should belong to (4) at e. -/
theorem local_cover (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (rot : hs_perp_motion Q R) (fe : R f e)
    (fibre : ∀ x, Contact.Agree Q f x e → Contact.A Q e x) (x : X) :
    (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x := by
  have run := ((raw_whole sym loop).mp whole).1
  have read : ∀ y, ∃ a, Aligned Q e a ∧ Same Q e y a := fun y =>
    (raw_projection sym loop whole y).imp
      (fun _ h => ⟨frame_direction.mp h.1,(frame_directional sym).mp h.2⟩)
  obtain ⟨y,xy⟩ := rot.1.left x
  obtain ⟨a,ea,ya⟩ := read y
  rcases contact_reach sym loop run ea with blank|⟨H,G,p,h⟩
  · have fx := rr_quiet rot.1.flip fe xy (show sx_quiet Q e y from
      fun t et yt => blank t ((ya t et).mp yt))
    exact .inr (frame_direction.mp (fibre x ((frame_directional sym).mpr (fun t ft =>
      ⟨fun h => (fx t ft h).elim,fun h => (rot.2 f e fe t (total_aligned_flip (rw_align ft)) (sym _ _ h)).elim⟩))))
  obtain ⟨u,eu⟩ := p.2.1.1 e
  have along := (p.2.1.2.2 eu e).mp am_unit
  have yu := ((rw_same sym).mpr ya u (rw_line.mpr along)).mpr ((p.2.2 h eu).mp loop)
  obtain ⟨t,tu⟩ := rot.1.right u
  exact .inl (rw_hit sym (rw_line.mpr ((ir_aligned rot.1 fe tu).mpr along))
    ((rot.1.edge xy tu).mpr yu))


/-- Any direction meeting the first axis has all its readings
    represented there. Move one contact to the reference first. -/
theorem local_proxy (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (et : Radial Q e t) (kt : Q k t) (x : X) :
    ∃ a, Aligned Q e a ∧ Same Q k x a := by
  obtain ⟨run,read⟩ := (raw_whole sym loop).mp whole
  obtain ⟨_,_,p,h⟩ := (contact_reach sym loop run (rw_align et)).resolve_left
    (fun z => z k (sym _ _ kt))
  obtain ⟨u,uk⟩ := p.2.1.2.1 k
  have ue := (p.2.2 h uk).mpr (sym _ _ kt)
  obtain ⟨a,r⟩ := read u x
  have s := (early_contact_read sym loop zero rot fe whole cover (sym _ _ ue) r.1).mp r
  exact ⟨a,frame_direction.mp r.1,rsl_read sym (sc_swap sym p) uk s⟩

/-- The representatives of every live test can be found on one
    of the two axes. No joint separation is used. -/
theorem local_represent (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x) (live : ¬ Origin Q k) (x : X) :
    ∃ a, (Aligned Q e a ∨ Aligned Q f a) ∧ Same Q k x a := by
  rcases cover k with ⟨t,ft,kt⟩|ek
  · obtain ⟨u,ku⟩ := rot.1.left k
    obtain ⟨v,xv⟩ := rot.1.left x
    obtain ⟨w,tw,_,ew⟩ := rot.1.ray fe ft
    obtain ⟨b,eb,vb⟩ := local_proxy sym loop zero rot fe whole cover ew
      ((rot.1.edge ku tw).mp kt) v
    obtain ⟨a,ab⟩ := rot.1.right b
    exact ⟨a,.inr ((ir_aligned rot.1 fe ab).mpr eb),hs_turn_same rot.1.flip ku xv ab vb⟩
  have run := ((raw_whole sym loop).mp whole).1
  obtain ⟨_,_,p,h⟩ := (contact_reach sym loop run ek).resolve_left live
  obtain ⟨a,ea,xa⟩ := raw_projection sym loop whole x
  exact ⟨a,.inl (frame_direction.mp ea),rsl_read sym p h ((frame_directional sym).mp xa)⟩

#print axioms local_unit
#print axioms local_cover
#print axioms local_proxy
#print axioms local_represent
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
