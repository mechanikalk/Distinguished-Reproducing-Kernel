import OPOrbitTag

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}


/-- A prime divisor of X with 2X=σ(r^k)+1 sees the second
    return r^(k+1) + r = 2. Squaring it produces a second base. -/
theorem op_orbit_mark {A B Y K T V W : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hr : CountPrime Q e o r)
    (hg : rc_count Q e o g) (eg : Smaller Q e o e g) (dg : IntrinsicSum Q d g r)
    (pow : rpow_at Q e o r k A) (first : DivisorRead Q e o A h B)
    (be : IntrinsicSum Q B e Y) (zz : IntrinsicSum Q z z Y)
    (hq : CountPrime Q e o q) (qz : CountDvd Q e o q z)
    (full : rpow_at Q e o q j a) (power : DivisorRead Q e o a i b)
    (rx : rpow_at Q e o r x b) (le : IntrinsicSum Q j e l) (nj : ¬ SameRow Q j o)
    (lm : Within Q e o l m) (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (mm : IntrinsicSum Q m m K) (kk : IntrinsicSum Q K K T)
    (te : IntrinsicSum Q T e V) (vk : am_mul Q e o V K W) : Smaller Q e o x W := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨L,ke⟩ := plus k e
  obtain ⟨u,_,ru,_⟩ := rpow_total w (cd_axis w hr.1) (rc_succ (rpow_count pow) ke)
  obtain ⟨c,rc⟩ := plus r u
  have cd := op_orbit_sum w two hr pow first be zz hq qz ke ru rc
  obtain ⟨_,_,_,_,_,_,rv,sv,hs,es,rs,_,rr,st⟩ := op_orbit_step_square w two hr hq hg eg dg ru rc cd
  exact op_orbit_short w hr hq hs es rs rr st rv sv full power rx le nj lm hm nm mm kk te vk

#print axioms op_orbit_mark
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
