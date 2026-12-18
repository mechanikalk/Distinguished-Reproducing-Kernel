import RHEarlyCycle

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


/-- A nontrivial square of a four-cycle acts by negation on the
    whole reference direction. No sign operation is provided. -/
theorem early_axis_half (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (p : Contact.Paired Q H H) (ei : H e i) (step : H i n)
    (nb : H n b) (be : H b e) (ne : ¬ Contact.Row Q e n)
    (ex : Contact.A Q e x) (xy : H x y) (yz : H y z) : AxisSum Q f o x z o := by
  have run := ((raw_whole sym loop).mp whole).1
  have off : ¬ ∀ t, Contact.A Q e t :=
    fun all => rot.2 f e fe e (frame_direction.mp (all f)) loop
  have h := repeat_paired.mp p
  have sq := sc_join h h
  have en : Chain H H e n := ⟨i,ei,step⟩
  have ae := (sq.1.2.2 en e).mp am_unit
  have one := am_of (o := o) (sc_refl Q) (x := e) (e := e) rfl rfl
  have canc := (axis_two_roots sym loop zero rot fe run cover both slide oe
    am_unit ae one (am_of sq en ⟨b,nb,be⟩)).resolve_left ne
  have nx := am_of (o := o) sq en (show Chain H H x z from ⟨y,xy,yz⟩)
  have xn := early_mul_comm sym loop run zero off
    (early_order sym loop zero rot fe run slide oe) ex nx
  obtain ⟨xe,xo⟩ := early_scale_mark sym loop run zero off ex
  exact axis_sum_distrib sym loop run zero off canc xe xn xo

/-- Each reading of x cancels the corresponding reading after
    two steps, including readings away from the two marked axes. -/
theorem early_half_read (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (p : Contact.Paired Q H H) (ei : H e i) (step : H i n)
    (nb : H n b) (be : H b e) (ne : ¬ Contact.Row Q e n)
    (xy : H x y) (yz : H y z) (k : X) :
    ∃ a c, RawRead Q e k x a ∧ RawRead Q e k z c ∧ AxisSum Q f o a c o := by
  obtain ⟨run,total⟩ := (raw_whole sym loop).mp whole
  obtain ⟨a,r⟩ := total k x
  obtain ⟨u,au⟩ := p.1.1 a
  obtain ⟨c,uc⟩ := p.1.1 u
  have h := repeat_paired.mp p
  have inv := rb_shift_back (sc_swap sym h)
  have ec := frame_direction.mpr ((h.1.2.2 uc e).mp ((h.1.2.2 au e).mp (frame_direction.mp r.1)))
  have kz := raw_of_match sym loop run ec (raw_second (raw_second r.2.1 inv xy au) inv yz uc)
  exact ⟨a,c,r,kz,early_axis_half sym loop zero rot fe whole cover both slide oe
    p ei step nb be ne r.1 au uc⟩

/-- The square of this same motion is minus identity on every
    point, expressed by adding that point to its second image. -/
theorem early_half (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (p : Contact.Paired Q H H) (ei : H e i) (step : H i n)
    (nb : H n b) (be : H b e) (ne : ¬ Contact.Row Q e n)
    (xy : H x y) (yz : H y z) : IntrinsicSum Q x z o := by
  have run := ((raw_whole sym loop).mp whole).1
  obtain ⟨v,xz⟩ := (early_intrinsic_reversible sym loop zero rot fe run cover both slide oe).toProbeSum.total x z
  have cancel (k : X) : Contact.Match Q k v k o := by
    obtain ⟨_,_,a,c,add⟩ := early_half_read sym loop zero rot fe whole cover both slide oe
      p ei step nb be ne xy yz k
    have r := early_linear sym loop zero rot fe slide oe whole cover both a c xz add
    intro A B q l t kl _
    obtain ⟨s,es⟩ := q.1.1 e
    exact (r.2.1 A B q l s kl es).trans
      ⟨fun hit => (zero _ (sym _ _ hit)).elim,fun hit => (zero _ (sym _ _ hit)).elim⟩
  have vo := both v o (raw_agree sym loop run (cancel e))
    ((frame_directional sym).mpr (early_transverse_agree sym loop rot fe run (cancel f)))
  exact (ir_carry_sum (dc_rows sym) am_refl am_refl vo).mp xz

#print axioms early_axis_half
#print axioms early_half_read
#print axioms early_half
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
