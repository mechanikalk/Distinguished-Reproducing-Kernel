import RHEarlyScale
import RHEarlyBasis
import RHEarlyPairLinear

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


/-- Construct the point having prescribed readings in an orthogonal
    pair by adding scalar multiples of its two columns. -/
theorem early_synthesis (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (ortho : RawRead Q e i i e ∧ RawRead Q e j j e ∧ RawRead Q e i j o ∧ RawRead Q e j i o)
    (ea : Contact.A Q e a) (eb : Contact.A Q e b) :
    ∃ u v z, am_mul Q e o a i u ∧ am_mul Q e o b j v ∧ IntrinsicSum Q u v z ∧
      RawRead Q e i z a ∧ RawRead Q e j z b := by
  have run := ((raw_whole sym loop).mp whole).1
  have off : ¬ ∀ t, Contact.A Q e t :=
    fun all => rot.2 f e fe e (frame_direction.mp (all f)) loop
  obtain ⟨ii,jj,ij,ji⟩ := ortho
  obtain ⟨u,ai⟩ := early_total sym loop run zero ea i
  obtain ⟨v,bj⟩ := early_total sym loop run zero eb j
  obtain ⟨ae,ao⟩ := early_scale_mark sym loop run zero off ea
  obtain ⟨be,bo⟩ := early_scale_mark sym loop run zero off eb
  obtain ⟨z,uv⟩ := (early_intrinsic_reversible sym loop zero rot fe run cover both slide oe).toProbeSum.total u v
  exact ⟨u,v,z,ai,bj,uv,
    early_linear sym loop zero rot fe slide oe whole cover both
      (early_scale_read sym loop run zero off ii ai ae)
      (early_scale_read sym loop run zero off ij bj bo) uv
      (axis_sum_right sym loop zero run slide oe (frame_direction.mp ea)),
    early_linear sym loop zero rot fe slide oe whole cover both
      (early_scale_read sym loop run zero off ji ai ao)
      (early_scale_read sym loop run zero off jj bj be) uv (axis_sum_left o f b)⟩

/-- Expansion in any orthogonal pair that separates points. Reversed
    readings of the first input supply conjugation intrinsically. -/
theorem early_expansion (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (ortho : RawRead Q e i i e ∧ RawRead Q e j j e ∧ RawRead Q e i j o ∧ RawRead Q e j i o)
    (sep : ∀ {p q}, Contact.Match Q i p i q → Contact.Match Q j p j q → SameRow Q p q)
    (xi : RawRead Q e x i a) (xj : RawRead Q e x j b)
    (iy : RawRead Q e i y c) (jy : RawRead Q e j y d)
    (ca : am_mul Q e o c a u) (db : am_mul Q e o d b v)
    (add : AxisSum Q f o u v z) : RawRead Q e x y z := by
  have run := ((raw_whole sym loop).mp whole).1
  have off : ¬ ∀ t, Contact.A Q e t :=
    fun all => rot.2 f e fe e (frame_direction.mp (all f)) loop
  obtain ⟨s,t,w,ci,dj,st,iw,jw⟩ := early_synthesis sym loop zero rot fe whole cover both slide oe
    ortho iy.1 jy.1
  have wy := sep (raw_chain iw.2.1 (raw_flip iy.2.1)) (raw_chain jw.2.1 (raw_flip jy.2.1))
  have xs := early_scale_read sym loop run zero off xi ci ca
  have xt := early_scale_read sym loop run zero off xj dj db
  have xw := early_linear sym loop zero rot fe slide oe whole cover both xs xt st add
  exact raw_of_match sym loop run xw.1 (fun _ _ p _ _ h g =>
    (rw_column sym wy).symm.trans (xw.2.1 _ _ p _ _ h g))

#print axioms early_synthesis
#print axioms early_expansion
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
