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

/-- Normalize a positive axial reading that is silent in the transverse
    direction. Only the one fibre at the contact of e is tested. -/
theorem pin_split (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e)
    (pin : ∀ x, Q x e → sx_quiet Q f x → SameRow Q x e)
    (miss : sx_quiet Q f x) :
    Aligned Q e x ∨ sx_quiet Q e x := by
  have run := ((raw_whole sym loop).mp whole).1
  obtain ⟨a,ea,xa⟩ := raw_projection sym loop whole x
  rcases contact_reach sym loop run (frame_direction.mp ea) with z|⟨_,_,p,h⟩
  · exact .inr (fun t et xt => z t ((xa t (frame_direction.mpr (rw_align et))).mp xt))
  obtain ⟨b,k⟩ := p.2.1.1 e
  have eb := (p.2.1.2.2 k e).mp am_unit
  have xb := (xa b (frame_direction.mpr eb)).mpr ((p.2.2 h k).mp loop)
  obtain ⟨u,ux⟩ := p.1.2.1 x
  have ue := (p.2.2 ux k).mpr xb
  have row := pin u ue (oc_quiet sym (rb_shift_back p) ux miss)
  exact .inl ((p.1.2.2 ux e).mp (am_along am_unit (am_rev row)))

/-- A point missed at both directions lands at the marked row
    under the forward change. This applies also to every blank. -/
theorem pin_landing (loop : Q e e)
    (rot : hs_perp_motion Q R) (fe : R f e)
    (m : ContactForward Q f M) (fy : M f y) (ye : Q y e)
    (pin : ∀ x, Q x e → sx_quiet Q f x → SameRow Q x e)
    (ex : sx_quiet Q e x) (fx : sx_quiet Q f x) (xu : M x u) :
    SameRow Q u e := by
  have ne : ¬ Origin Q e := fun h => h e loop
  have same : Same Q e f x := fun t et =>
    ⟨fun q => (hs_perp_line rot fe (rw_align et) q).elim,fun q => (ex t et q).elim⟩
  exact pin u ((m.2.1 ne fy xu same e (.inl rfl)).mp ye)
    (fun t ft ut => fx t ft ((m.2.2 xu t ft).mpr ut))

/-- Silence of the predecessor n at e is symmetric here because
    two applications of the perpendicular transport carry n to e. -/
theorem pin_reverse (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (rot : hs_perp_motion Q R) (fe : R f e) (nf : R n f)
    (run : Contact.Reproduce Q e) (silent : sx_quiet Q e n) : sx_quiet Q n e := by
  intro t nt et
  obtain ⟨a,ta⟩ := rot.1.left t
  obtain ⟨b,ab⟩ := rot.1.left a
  have eb := (ir_aligned rot.1 fe ab).mp ((ir_aligned rot.1 nf ta).mp (rw_align nt))
  have live : ¬ Origin Q b := fun h =>
    (rot.1.origin ta).mpr ((rot.1.origin ab).mpr h) e (sym _ _ et)
  obtain ⟨_,_,p,h⟩ := (contact_reach sym loop run eb).resolve_left live
  have q := ir_pair rot.1.flip (ir_pair rot.1.flip p)
  obtain ⟨v,ve⟩ := q.2.1.2.1 e
  have ev := (q.2.1.2.2 ve e).mpr am_unit
  have nv := (q.2.2 ⟨f,a,nf,ta,e,b,fe,ab,h⟩ ve).mpr (sym _ _ et)
  obtain ⟨w,ew,nw⟩ := rw_hit sym (rw_line.mpr ev) nv
  exact silent w ew nw

/-- The predecessor of f cannot be missed at e. Otherwise the
    forward image of f would be silent there, and rotation would
    put it on e while carrying an extra forbidden contact. -/
theorem pin_predecessor_axis (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (rot : hs_perp_motion Q R) (fe : R f e) (nf : R n f)
    (m : ContactForward Q f M) (fy : M f y) (ye : Q y e)
    (pin : ∀ x, Q x e → sx_quiet Q f x → SameRow Q x e) :
    Aligned Q e n := by
  have run := ((raw_whole sym loop).mp whole).1
  have miss : sx_quiet Q f n := fun t ft => hs_perp_line rot nf (rw_align ft)
  apply (pin_split sym loop whole pin miss).resolve_right
  intro silent
  have en := pin_reverse sym loop rot fe nf run silent
  obtain ⟨o,zero⟩ := contact_empty sym loop rot fe run (raw_projection sym loop whole)
  obtain ⟨u,ou⟩ := m.1 o
  have ue := pin_landing loop rot fe m fy ye pin
    (fun t _ => zero t) (fun t _ => zero t) ou
  have ff := (rot.1.edge fe fe).mpr loop
  have nn := (rot.1.edge nf nf).mpr ff
  have nz : ¬ Origin Q n := fun h => h n nn
  have fo : Same Q n f o := fun t nt =>
    ⟨fun q => (rot.2 n f nf t (total_aligned_flip (rw_align nt)) (sym _ _ q)).elim,
      fun q => (zero t q).elim⟩
  have yn : sx_quiet Q n y := fun t nt yt => en t nt
    ((ue t).mp ((m.2.1 nz fy ou fo t nt).mp yt))
  obtain ⟨v,yv⟩ := rot.1.left y
  obtain ⟨j,ej⟩ := rot.1.left e
  have yf := (m.2.2 fy f (.inl rfl)).mp ff
  have ve := pin v ((rot.1.edge yv fe).mp yf) (rr_quiet rot.1 nf yv yn)
  exact rot.2 e j ej e am_unit ((ve j).mp ((rot.1.edge yv ej).mp ye))

#print axioms pin_split
#print axioms pin_landing
#print axioms pin_reverse
#print axioms pin_predecessor_axis
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
