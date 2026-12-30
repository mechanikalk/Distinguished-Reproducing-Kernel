import BWMeasure
import BWFirst
import BWSquare
import BWAgain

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
variable {g h A B E F G H J N R S T U V W Y Z : X}

/-- Start with an arbitrary first observation. Every reverse
    measurement gives a contact, and every contact is recovered. -/
theorem bw_cycle (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j) (qj : am_mul Q e o q j N) (qq : IntrinsicSum Q q q l)
    (cube : hs_cube Q e o d c) (hu : ZRational Q e o u)
    (nu : ¬ SameRow Q u o) (un : am_mul Q e o u n d)
    (qd : am_mul Q e o q d A) (Ad : am_mul Q e o A d J)
    (aa : IntrinsicSum Q A A H) (he : IntrinsicSum Q H E o) (jf : IntrinsicSum Q J F o)
    (hJ : rc_count Q e o J) (nJ : ¬ SameRow Q J o)
    (pt : BJPoint Q e o c x U) (xr : IntrinsicSum Q x d R) (nr : ¬ SameRow Q R o)
    (first : BWFirst Q e o n c u x U V B) :
    BZDual Q e o A J V B ∧ ¬ SameRow Q U o ∧
    (∃ y Y, BWAgain Q e o d j A J V B y ∧ BJPoint Q e o c y Y) ∧
    ∀ z, BWAgain Q e o d j A J V B z ↔ BJThird Q e o d x U x U z := by
  obtain ⟨nv,left,m,S,G,b,rs,sum,va,mm,mr,sb,mb,_⟩ :=
    bw_track w kc lc hi hp pn two en nn qj qq cube hu nu un qd Ad xr first
  have nm := fun mo => nv ((am_zero w mm).mpr (.inl mo))
  have ny := aq_live w mr nm nr
  obtain ⟨p',rp,hit,_⟩ := bp_slope_contact w pt.1 pt.2.1 ny
  obtain ⟨a,xx⟩ := (an_group w).reversible.toProbeSum.total x x
  obtain ⟨t,pp,_⟩ := am_total w (zr_axis w rp) p'
  have back : ∀ z, BWAgain Q e o d j A J V B z → IntrinsicSum Q a z t := by
    rintro z ⟨Z,Y,v,T,C,r,⟨_,_,_,_,_,mv,_,vv,_⟩,zd,jr⟩
    exact bw_turn w two en nn qd Ad xr rs nr sum va mm mr sb mb nv mv vv hit pp xx zd jr
  have third := fun z step =>
    show BJThird Q e o d x U x U z from ⟨p',a,t,xx,back z step,pp,.inr ⟨am_refl,hit⟩⟩
  obtain ⟨z,step⟩ := bw_again w two en qd Ad aa he jf nn hJ nJ left nv
  obtain ⟨Y,out⟩ := br_tangent w pt rp hit xx (back z step) pp
  exact ⟨left,ny,⟨z,Y,step,out⟩,fun y => ⟨third y,fun other =>
    bw_move w step (bw_unique w pt ny (third z step) other)⟩⟩

/-- A point supporting contact has nonzero anchor distance. -/
theorem bw_live (w : rw_marked Q e o f M D P)
    (cube : hs_cube Q e o d c) (smooth : ¬ FibreSingular Q e o c)
    (pt : BJPoint Q e o c x U) (xr : IntrinsicSum Q x d R)
    (third : BJThird Q e o d x U x U z) : ¬ SameRow Q R o := by
  obtain ⟨_,_,_,_,_,_,cases'⟩ := third
  have hit := (cases'.resolve_left (fun h => h.1 am_refl)).2
  have ny := bp_contact_live w smooth pt.2.2 hit
  obtain ⟨_,_,xc,yy,sum⟩ := pt.2.2
  obtain ⟨_,_,_,_,_,_,_,_,prod⟩ := bw_factor w cube xr xc sum
  intro ro
  exact ((am_zero w yy).mp ((am_zero w prod).mpr (.inl ro))).elim ny ny

#print axioms bw_cycle
#print axioms bw_live
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
