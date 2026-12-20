import OPLiftExact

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

/-- Fix the divisor of the original point. For every index the same
    divisor returns. Its square returns exactly in the cofactor class. -/
theorem op_lift_product (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (two : IntrinsicSum Q e e d) (hp : rc_count Q e o p)
    (hh : rc_count Q e o h) (dbl : IntrinsicSum Q h h x)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e b) (xi : IntrinsicSum Q x i u)
    (hv : rc_count Q e o v) (pv : am_mul Q e o p v b) :
    (∃ r l, Gaussian Q e o i r ∧ Divides Q e o i r u ∧
      NormAt Q e o r p ∧ am_mul Q e o r r l) ∧
    ∀ r l, Gaussian Q e o i r → Divides Q e o i r u →
      NormAt Q e o r p → am_mul Q e o r r l →
      ∀ y, rc_count Q e o y →
        ∃ t g z n, am_mul Q e o p y t ∧ IntrinsicSum Q t d g ∧
          am_mul Q e o g h z ∧ IntrinsicSum Q z i n ∧ Divides Q e o i r n ∧
          (Divides Q e o i l n ↔ CongruentCount Q e o p y v) := by
  have hx := count_add w hh hh dbl
  have np : ¬ SameRow Q p o := fun po => roc_live w (count_mul w hx hx xx) ae
    ((am_zero w pv).mpr (.inl po))
  constructor
  · obtain ⟨r,hr,ru,rp⟩ := ((op_divisors w hi hx xx ae xi).1 p hp).2.2.mp ⟨v,hv,pv⟩
    obtain ⟨l,rr,_⟩ := am_total w (gaussian_axis w hr) r
    exact ⟨r,l,hr,ru,rp,rr⟩
  intro r l hr ru rp rr y hy
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨q,_,pp⟩ := cd_mul w hp hp
  obtain ⟨t,ht,py⟩ := cd_mul w hp hy
  obtain ⟨g,td⟩ := plus t d
  obtain ⟨z,hz,gh⟩ := cd_mul w (count_add w ht (rc_succ (count_one w) two) td) hh
  obtain ⟨n,zi⟩ := plus z i
  obtain ⟨j,hj,th⟩ := cd_mul w ht hh
  have jx := ad_right w (an_group w) td th ((ri_double w two).mpr dbl) gh
  have pj := cd_trans w (show CountDvd Q e o p t from ⟨y,hy,py⟩) ⟨h,hh,th⟩
  have rj := (op_scalar w hi hx xi hr ru rp hj).mpr pj
  have rn := (multiples_linear w hi r).1 rj ru (az_rotate w jx xi zi)
  obtain ⟨c,_,zz⟩ := cd_mul w hz hz
  obtain ⟨s,ce⟩ := plus c e
  have both := op_product w hi hz zz ce zi pp hr hr rn rn rp rp rr
  have hit := op_lift_step w two hp np pp hh dbl xx ae hv pv hy py td gh zz ce
  exact ⟨t,g,z,n,py,td,gh,zi,rn,fun dn => hit.mp (both.mpr dn),fun yv => both.mp (hit.mpr yv)⟩

#print axioms op_lift_product
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
