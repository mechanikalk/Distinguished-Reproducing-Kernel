import RHEarlyConjRead
import RHEarlyAddLaws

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


/-- If b is the transverse reading of x and d its adjoint, place
    b on the transverse axis. The resulting point has the transverse
    reading of x and reports the product b d against x. -/
theorem early_transverse_value (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (whole : WholeReading Q e)
    (read : RawRead Q e f x b) (bd : am_star Q e o b d) (mul : am_mul Q e o b d u) :
    ∃ w, Same Q e o w ∧ Same Q f x w ∧ RawRead Q e x w u := by
  have run := ((raw_whole sym loop).mp whole).1
  have off : ¬ ∀ t, Contact.A Q e t :=
    fun all => rot.2 f e fe e (frame_direction.mp (all f)) loop
  rcases (early_action sym loop run zero off).mp mul with ⟨zb,zu⟩|⟨H,G,h,eb,du⟩
  · have match0 : Contact.Match Q f o e b := fun _ _ _ i j _ _ =>
      ⟨fun q => (zero i (sym _ _ q)).elim,fun q => (zb j (sym _ _ q)).elim⟩
    refine ⟨o,fun _ _ => Iff.rfl,early_transverse_agree sym loop rot fe run
      (raw_chain read.2.1 (raw_flip match0)),.inr (fun ⟨t,_,ut⟩ => zu t ut),?_,.inl zu⟩
    exact fun _ _ _ i j _ _ =>
      ⟨fun q => (zero i (sym _ _ q)).elim,fun q => (zu j (sym _ _ q)).elim⟩
  obtain ⟨w,fw⟩ := h.1.1 f
  have ff := (rot.1.edge fe fe).mpr loop
  have unit := (raw_contact sym loop whole f f).mp ff
  have inv := rb_shift_back (sc_swap sym h)
  have fw' := raw_second unit.2.1 inv fw eb
  have dx := ((early_star_iff sym loop run zero off).mp bd).2
  have xf := raw_chain (raw_transpose sym read.2.1) dx.2.1
  have eu := early_product_axis sym loop run zero off mul dx.1
  have quiet := oc_quiet sym h fw (fun t et => hs_perp_line rot fe (rw_align et))
  exact ⟨w,fun t et => ⟨fun q => (zero t q).elim,fun q => (quiet t et q).elim⟩,
    early_transverse_agree sym loop rot fe run (raw_chain read.2.1 (raw_flip fw')),
    raw_of_match sym loop run eu (raw_second xf inv fw du)⟩

/-- At every contact of the reference mark, the diagonal is one
    plus the product of the transverse reading with its adjoint.
    The only slide used is the witness for this addition. -/
theorem early_contact_norm (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (xe : Q x e) (read : RawRead Q e f x b) (bd : am_star Q e o b d)
    (mul : am_mul Q e o b d u) (sum : AxisSum Q f o e u a) :
    RawRead Q e x x a := by
  have run := ((raw_whole sym loop).mp whole).1
  obtain ⟨w,ow,xw,val⟩ := early_transverse_value sym loop zero rot fe whole read bd mul
  have wu := (early_contact_read sym loop zero rot fe whole cover xe val.1).mp val
  have ea := axis_sum_closed sym loop zero rot fe run cover sum (frame_direction.mp val.1)
  obtain ⟨_,m,oe,ua⟩ := sum
  obtain ⟨z,wz⟩ := m.toParallel.total w
  have ez := (m.toParallel.compare (fun q => q e loop) oe wz).mp ow
  have ex := rb_shift_meet sym loop xe
  have xz := both x z ((frame_directional sym).mpr
    (fun t et => (ex t et).symm.trans (ez t et)))
    ((frame_directional sym).mpr (fun t ft => (xw t ft).trans (m.along wz t ft)))
  have za := (m.toParallel.compare (fun q => q e xe) wz ua).mp wu
  exact (early_contact_read sym loop zero rot fe whole cover xe (frame_direction.mpr ea)).mpr
    (fun t xt => (xz t).trans (za t xt))

#print axioms early_transverse_value
#print axioms early_contact_norm
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
