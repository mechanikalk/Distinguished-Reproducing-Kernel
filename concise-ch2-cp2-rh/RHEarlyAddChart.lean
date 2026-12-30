import RHEarlyAddLaws
import RHContactUnique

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

/-- An axial increment of a compatible operation preserves the
    transverse reading. -/
theorem axis_sum_forward (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    {W : X → X → X → Prop} (probe : ProbeSum Q W)
    (ea : Aligned Q e a) : ContactForward Q f (W a) := by
  have nf : ¬ Origin Q f := fun z => (rot.1.origin fe).mp z e loop
  have off := ge_off sym nf (fun t et => hs_perp_line rot fe (rw_align et))
  have silent := hs_axis_quiet sym rot fe zero
    (fun al => hs_closure_axes zero sym (repeat_closure sym loop run) al) off ea
  have oa : Same Q f o a := fun t ft =>
    ⟨fun h => (zero t h).elim,fun h => (silent t ft h).elim⟩
  exact
    ⟨probe.total a,fun nk h k s => probe.compatible nk (fun _ _ => Iff.rfl) s h k,
      fun {_ _} h => probe.compatible nf oa (fun _ _ => Iff.rfl) (probe.zero zero _).1 h⟩

/-- Any operation preserving all directional comparisons and having
    the blank as identity agrees with the constructed slides. The
    operation itself provides the unit slide. -/
theorem axis_sum_probe (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    {W : X → X → X → Prop} (probe : ProbeSum Q W) (ax : W a x u)
    (ea : Aligned Q e a) : AxisSum Q f o a x u := by
  have fw := axis_sum_forward sym loop zero rot fe run probe ea
  have step := axis_sum_forward sym loop zero rot fe run probe am_unit
  have slide := early_slide sym loop zero rot fe run cover both step (probe.zero zero e).2
  have oe : ∃ z, W e o z ∧ SameRow Q z e := ⟨e,(probe.zero zero e).2,am_refl⟩
  obtain ⟨v,_,m,ma,xv⟩ := axis_sum_total sym loop zero run slide oe ea x
  have uv := early_coincide sym loop zero rot fe run cover both
    fw (probe.zero zero a).2 m ma ax xv
  exact axis_sum_move sym ⟨_,m,ma,xv⟩ am_refl am_refl (am_rev uv)

/-- In a recovered geometry the slide construction gives exactly
    intrinsic addition by an axial value, including on ambient inputs. -/
theorem axis_sum_iff (h : DirectionTests Q e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) :
    AxisSum Q f o a x u ↔ Aligned Q e a ∧ IntrinsicSum Q a x u := by
  obtain ⟨_,_,_,_,_,w⟩ := contact_chart h
  have probe := (an_group w).reversible.toProbeSum
  have cover := hs_frame_cover w rot fe
  have both := contact_joint w h.2.1 rot fe
  constructor
  · intro ax
    have ea := axis_sum_axis zero cover ax
    obtain ⟨v,av⟩ := probe.total a x
    have vu := axis_sum_single h.1 h.2.1 zero rot fe h.2.2.1 cover both
      (axis_sum_probe h.1 h.2.1 zero rot fe h.2.2.1 cover both probe av ea) ax
    exact ⟨ea,(ag_rows w am_refl am_refl vu).mp av⟩
  rintro ⟨ea,ax⟩
  exact axis_sum_probe h.1 h.2.1 zero rot fe h.2.2.1 cover both probe ax ea

#print axioms axis_sum_forward
#print axioms axis_sum_probe
#print axioms axis_sum_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
