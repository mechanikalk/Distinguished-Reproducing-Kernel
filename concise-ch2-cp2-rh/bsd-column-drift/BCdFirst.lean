import BCdBase
import BEOrder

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
variable {N μ ν ξ : X}

/-- At the first power the predecessor is the unit. The same clearing
    gives N (u + l) + k (i + 1) = N k. -/
theorem bcd_first_exact (w : rw_marked Q e o f M D P)
    (hl : rc_count Q e o l) (hk : rc_count Q e o k)
    (Nv : IntrinsicSum Q N v z) (ep : IntrinsicSum Q e p z)
    (vi : IntrinsicSum Q v i y) (pay : BCdPay Q e o l k N a p y u)
    (ae : SameRow Q a e) (uj : IntrinsicSum Q u l j)
    (ie : IntrinsicSum Q i e b) (Nj : am_mul Q e o N j μ)
    (kb : am_mul Q e o k b ν) (Nk : am_mul Q e o N k ξ) :
    IntrinsicSum Q μ ν ξ := by
  have grp := an_group w
  obtain ⟨s,α,γ,η,ys,la,ua,ng,ks⟩ := pay
  obtain ⟨t,it⟩ := grp.reversible.toProbeSum.total i s
  have et := az_difference w (an_swap w ep) (an_swap w Nv) (az_rotate w vi it ys)
  have sb := az_rotate w (an_swap w it) ie (an_swap w et)
  have al := am_congr w la (am_one_right w (cd_axis w hl)) am_refl ae
  have gj := grp.single ((ag_rows w am_refl al am_refl).mp ua) uj
  have em := am_congr w ng Nj am_refl gj
  exact ag_distrib w sb (am_move w ks am_refl am_refl em) kb (aq_comm w Nk (cd_axis w hk))

/-- A counted shift at the first power leaves room for u and l together. -/
theorem bcd_first (w : rw_marked Q e o f M D P)
    (_hp : rc_count Q e o p) (hN : rc_count Q e o N) (nN : ¬ SameRow Q N o)
    (hl : rc_count Q e o l) (hk : rc_count Q e o k) (_hy : Whole Q e o y)
    (hi : rc_count Q e o i) (Nv : IntrinsicSum Q N v z) (ep : IntrinsicSum Q e p z)
    (vi : IntrinsicSum Q v i y) (pay : BCdPay Q e o l k N a p y u)
    (ae : SameRow Q a e) (uj : IntrinsicSum Q u l j) (hu : rc_count Q e o u) :
    Within Q e o j k := by
  have hj := count_add w hu hl uj
  obtain ⟨b,ie⟩ := (an_group w).reversible.toProbeSum.total i e
  obtain ⟨μ,_,Nj⟩ := cd_mul w hN hj
  obtain ⟨ν,hν,kb⟩ := cd_mul w hk (rc_succ hi ie)
  obtain ⟨ξ,_,Nk⟩ := cd_mul w hN hk
  exact be_order w hN nN hj hk Nj Nk
    ⟨ν,hν,bcd_first_exact w hl hk Nv ep vi pay ae uj ie Nj kb Nk⟩

#print axioms bcd_first_exact
#print axioms bcd_first
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
