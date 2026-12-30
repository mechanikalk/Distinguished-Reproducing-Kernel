import BMSlope
import BMCancel
import BMShift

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
variable {K L : X → X → X → Prop}


variable {g h A B C' D' E F G H J R S T U V W Y Z : X}

variable {C : X → X → X → X → X → X → X → X → X → X → Prop}

/-- Compare the two changes per unit of anchor distance. Each side
    may use its own diagonal shift. The common factor is free. -/
def BMFit (Q : X → X → Prop) (e o : X)
    (C : X → X → X → X → X → X → X → X → X → X → Prop) (s d g x y r t v : X) : Prop :=
  ∃ A B, BJChange Q e o C s d x A ∧ BJChange Q e o C s g y B ∧
    am_mul Q e o r v A ∧ am_mul Q e o t v B

/-- Exchange on a single chord fixes both the reference row and
    the common factor. No preferred diagonal shift is necessary. -/
theorem bm_fit (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (seq : HVSequence Q e o i p C) (en : IntrinsicSum Q e n q)
    (rs : Aligned Q e s) (rd : Aligned Q e d) (nd : ¬ SameRow Q d o)
    (rg : Aligned Q e g) (ng : ¬ SameRow Q g o)
    (two : IntrinsicSum Q e e n) (curve : BSDCubic Q e o K L i p n c)
    (pair : BGPair Q e o n c W k x U y V r t m R) :
    BMFit Q e o C s d g x y r t v ↔ IntrinsicSum Q q s o ∧ SameRow Q v R := by
  obtain ⟨pt,other,ne,xr,yt,nr,nt,_,_,mm,mr,mt,_⟩ := pair
  have left := fun T => bm_slope (T:=T) w kc lc hi hp pn en curve pt xr nr mr mm
  have right := fun T => bm_slope (T:=T) w kc lc hi hp pn en curve other yt nt mt mm
  constructor
  · rintro ⟨A,B,change,change',ra,tb⟩
    obtain ⟨h,qh⟩ := (an_group w).reversible.toProbeSum.total q s
    obtain ⟨E,ah,read⟩ := bm_shift w kc lc hi hp pn seq en rs rd nd qh change
    obtain ⟨F,bh,read'⟩ := bm_shift w kc lc hi hp pn seq en rs rg ng qh change'
    have diff := fun eq => ne ((an_group w).cancel (an_swap w xr) (an_swap w yt) eq)
    obtain ⟨ho,vr⟩ := bm_cancel w diff ra tb (left E read) (right F read') ah bh
    exact ⟨(ag_rows w am_refl am_refl ho).mp qh,vr⟩
  rintro ⟨qs,vr⟩
  obtain ⟨A,read,_⟩ := bp_read w kc lc hi hp pn two en pt.1
  obtain ⟨B,read',_⟩ := bp_read w kc lc hi hp pn two en other.1
  exact ⟨A,B,(bj_change w kc lc hi hp pn seq en qs rd nd (zr_axis w pt.1)).mpr read,
    (bj_change w kc lc hi hp pn seq en qs rg ng (zr_axis w other.1)).mpr read',
    am_move w (left A read) am_refl (am_rev vr) am_refl,
    am_move w (right B read') am_refl (am_rev vr) am_refl⟩

theorem bm_order (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (seq : HVSequence Q e o i p C) (en : IntrinsicSum Q e n q)
    (rs : Aligned Q e s) (rd : Aligned Q e d) (nd : ¬ SameRow Q d o)
    (rg : Aligned Q e g) (ng : ¬ SameRow Q g o)
    (two : IntrinsicSum Q e e n) (curve : BSDCubic Q e o K L i p n c)
    (pair : BGPair Q e o n c W k x U y V r t m R) :
    (∃ v, BMFit Q e o C s d g x y r t v) ↔ BSDOrderOne Q o C s := by
  have fit := fun v => bm_fit (v:=v) w kc lc hi hp pn seq en rs rd nd rg ng two curve pair
  exact Iff.trans ⟨fun ⟨v,h⟩ => ((fit v).mp h).1,fun qs => ⟨R,(fit R).mpr ⟨qs,am_refl⟩⟩⟩
    (bm_zero w hi hp pn seq en rs).symm

#print axioms BMFit
#print axioms bm_fit
#print axioms bm_order
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
