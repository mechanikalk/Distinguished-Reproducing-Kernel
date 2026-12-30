import RHContactRadial
import RHContactUnit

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


/-- A neutral, compatible total relation reads a corner of two
    consecutive perpendicular directions. Neither an opposite nor
    any algebraic law of the relation is an input. -/
theorem contact_corner {W : X → X → X → Prop}
    (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (probe : ProbeSum Q W)
    (entry : W e f x) : Same Q e x e ∧ Same Q f x f := by
  have ne : ¬ Origin Q e := fun z => z e loop
  have nf : ¬ Origin Q f := fun z => ne ((rot.1.origin fe).mp z)
  have f0 : Same Q e f o := fun t et =>
    ⟨fun h => (hs_perp_line rot fe (rw_align et) h).elim,fun h => (zero t h).elim⟩
  have e0 : Same Q f e o := fun t ft =>
    ⟨fun h => (rot.2 f e fe t (total_aligned_flip (rw_align ft)) (sym _ _ h)).elim,
      fun h => (zero t h).elim⟩
  exact ⟨probe.compatible ne (fun _ _ => Iff.rfl) f0 entry (probe.zero zero e).2,
    probe.compatible nf e0 (fun _ _ => Iff.rfl) entry (probe.zero zero f).1⟩

/-- Rotate the second corner. Its two readings agree with the
    first, so it has the same whole row. -/
theorem contact_corners {W : X → X → X → Prop}
    (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (nf : R n f)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (probe : ProbeSum Q W) (ex : W e f x) (fy : W f n y) (yv : R y v) :
    SameRow Q x v := by
  obtain ⟨xe,xf⟩ := contact_corner sym loop zero rot fe probe ex
  obtain ⟨yf,yn⟩ := contact_corner sym ((rot.1.edge fe fe).mpr loop) zero rot nf probe fy
  have ve := hs_turn_same rot.1 fe yv fe yf
  have vf := hs_turn_same rot.1 nf yv nf yn
  exact both x v
    ((frame_directional sym).mpr (fun t et => (xe t et).trans (ve t et).symm))
    ((frame_directional sym).mpr (fun t ft => (xf t ft).trans (vf t ft).symm))

/-- The combination of the first and third labels is silent on
    both the transverse direction and the first corner. -/
theorem contact_silences {W : X → X → X → Prop}
    (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (nf : R n f)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (probe : ProbeSum Q W) (ex : W e f x) (en : W e n z) :
    sx_quiet Q f z ∧ sx_quiet Q x z ∧ Q x e := by
  have ff := (rot.1.edge fe fe).mpr loop
  have live : ¬ Origin Q f := fun h => h f ff
  have e0 : Same Q f e o := fun t ft =>
    ⟨fun h => (rot.2 f e fe t (total_aligned_flip (rw_align ft)) (sym _ _ h)).elim,
      fun h => (zero t h).elim⟩
  have n0 : Same Q f n o := fun t ft =>
    ⟨fun h => (hs_perp_line rot nf (rw_align ft) h).elim,fun h => (zero t h).elim⟩
  have zo := probe.compatible live e0 n0 en (probe.zero zero o).1
  obtain ⟨xe,xf⟩ := contact_corner sym loop zero rot fe probe ex
  have hx := (xe e (.inl rfl)).mpr loop
  have kx := (xf f (.inl rfl)).mpr ff
  have nx : ¬ Origin Q x := fun h => h e hx
  obtain ⟨y,fy⟩ := probe.total f n
  obtain ⟨v,yv⟩ := rot.1.left y
  have xv := contact_corners sym loop zero rot fe nf both probe ex fy yv
  have ef := rb_shift_meet sym (sym _ _ hx) (sym _ _ kx)
  have zy := probe.compatible nx ef (fun _ _ => Iff.rfl) en fy
  refine ⟨fun t ft h => zero t ((zo t ft).mp h),?_,hx⟩
  intro t xt zt
  have vt := total_aligned_flip (am_along (total_aligned_flip (rw_align xt)) xv)
  exact hs_perp_line rot yv vt ((zy t xt).mp zt)

/-- Two applications of the perpendicular motion force an additive
    opposite, for every compatible probe and every row name. -/
theorem contact_opposite {W : X → X → X → Prop}
    (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (nf : R n f)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (probe : ProbeSum Q W) (en : W e n z) : Origin Q z := by
  obtain ⟨x,ex⟩ := probe.total e f
  obtain ⟨fz,xz,xe⟩ := contact_silences sym loop zero rot fe nf both probe ex en
  have ez := (cover z).resolve_left (fun ⟨t,ft,zt⟩ => fz t ft zt)
  rcases contact_reach sym loop run ez with blank|⟨_,_,p,h⟩
  · exact blank
  obtain ⟨v,xv⟩ := p.2.1.1 x
  have line := (p.2.1.2.2 xv x).mp am_unit
  obtain ⟨t,xt,zt⟩ := rw_hit sym (rw_line.mpr line) ((p.2.2 h xv).mp (sym _ _ xe))
  exact (xz t xt zt).elim

#print axioms contact_corner
#print axioms contact_corners
#print axioms contact_silences
#print axioms contact_opposite
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
