import QuatConjugate
import QuatBasis

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f i a b c x y k u v t s n : X}

/-- The second coordinate of the square is y times the trace of x.
    If y vanishes, x is itself a scalar quarter turn. In either case
    a square of minus one forces zero trace and unit norm. -/
theorem quat_square_minus_one (w : rw_marked Q e o f M D P) (en : IntrinsicSum Q e k o) :
    QuatMul Q e o x y x y k o ↔
      QuatNorm Q e o x y e ∧ ∃ z, am_star Q e o x z ∧ IntrinsicSum Q x z o := by
  constructor
  · rintro ⟨g,h,r,q,d,l,xg,yh,xx,yq,xy,yg,kq,dl⟩
    have rx := am_star_axis w xg
    have ry := am_star_axis w yh
    have neg : IntrinsicSum Q x g o := by
      rcases ro_cases w y with yo|ny
      · have qo := (am_zero w yq).mpr (.inl yo)
        have kr := (rc_add_zero w qo).mp kq
        have turn : Turn Q e o x := ⟨k,en,am_move w xx am_refl am_refl (am_rev kr)⟩
        exact (turn_star w turn xg).1
      have law := an_group w
      obtain ⟨z,sum⟩ := law.reversible.toProbeSum.total x g
      obtain ⟨j,yz,_⟩ := am_total w ry z
      have jo := law.single (ag_distrib w sum (aq_comm w xy ry) yg yz) dl
      have zo := ((am_zero w yz).mp jo).resolve_left ny
      exact (ag_rows w am_refl am_refl zo).mp sum
    obtain ⟨p,xp,_⟩ := am_total w rx g
    have rp := ag_distrib w neg xx xp (am_zero_right w rx)
    exact ⟨⟨p,q,⟨g,xg,xp⟩,⟨h,yh,yq⟩,az_difference w rp (an_swap w en) kq⟩,
      g,xg,neg⟩
  rintro ⟨⟨p,q,⟨g,xg,xp⟩,⟨h,yh,yq⟩,pq⟩,z,xz,sum⟩
  have rx := am_star_axis w xg
  have ry := am_star_axis w yh
  have neg := (ag_rows w am_refl (am_star_congr w xz xg am_refl) am_refl).mp sum
  obtain ⟨r,xx,_⟩ := am_total w rx x
  obtain ⟨d,xy,_⟩ := am_total w rx y
  obtain ⟨l,yg,_⟩ := am_total w ry g
  have pr := ag_distrib w (an_swap w neg) xp xx (am_zero_right w rx)
  exact ⟨g,h,r,q,d,l,xg,yh,xx,yq,xy,yg,az_difference w en pr pq,
    ag_distrib w neg (aq_comm w xy ry) yg (am_zero_right w ry)⟩

/-- With x = ia and y = b + ic, the norm is the sum of the three
    fixed squares. It equals the unit exactly for a square of minus one. -/
theorem quat_sphere (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (sa : am_star Q e o a a) (p : QuatPair Q e o i b c y)
    (ia : am_mul Q e o i a x) (aa : am_mul Q e o a a u)
    (bb : am_mul Q e o b b v) (cc : am_mul Q e o c c t)
    (vt : IntrinsicSum Q v t s) (us : IntrinsicSum Q u s n) (en : IntrinsicSum Q e k o) :
    QuatNorm Q e o x y n ∧ (QuatMul Q e o x y x y k o ↔ SameRow Q n e) := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have px : QuatPair Q e o i o a x := ⟨am_star_zero,sa,x,ia,(zero x).1⟩
  have xu := quat_pair_norm w hi px am_zero_left aa (zero u).1
  have ys := quat_pair_norm w hi p bb cc vt
  have norm : QuatNorm Q e o x y n := ⟨u,s,xu,ys,us⟩
  refine ⟨norm,?_⟩
  constructor
  · exact fun sq => quat_norm_unique w norm ((quat_square_minus_one w en).mp sq).1
  intro ne
  obtain ⟨z,_,xz,_⟩ := am_star_total w (quat_pair_axis w px)
  exact (quat_square_minus_one w en).mpr
    ⟨⟨u,s,xu,ys,(ag_rows w am_refl am_refl ne).mp us⟩,
      z,xz,(polar_angular_imaginary w hi xz).mpr ⟨a,sa,ia⟩⟩

/-- Every root occurs on this sphere for every allowed scalar turn.
    No coordinate or alignment hypothesis is imposed on the candidate. -/
theorem quat_sphere_iff (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (en : IntrinsicSum Q e k o) :
    QuatMul Q e o x y x y k o ↔
      ∃ a b c u v t s, am_star Q e o a a ∧ QuatPair Q e o i b c y ∧
        am_mul Q e o i a x ∧ am_mul Q e o a a u ∧ am_mul Q e o b b v ∧
        am_mul Q e o c c t ∧ IntrinsicSum Q v t s ∧ IntrinsicSum Q u s e := by
  constructor
  · intro sq
    obtain ⟨⟨_,_,_,⟨_,yh,_⟩,_⟩,z,xz,neg⟩ := (quat_square_minus_one w en).mp sq
    obtain ⟨a,sa,ia⟩ := (polar_angular_imaginary w hi xz).mp neg
    obtain ⟨b,c,p⟩ := quat_pair_total w hi (am_star_axis w yh)
    obtain ⟨u,aa,_⟩ := am_total w (am_star_axis w sa) a
    obtain ⟨v,bb,_⟩ := am_total w (am_star_axis w p.1) b
    obtain ⟨t,cc,_⟩ := am_total w (am_star_axis w p.2.1) c
    have plus := (an_group w).reversible.toProbeSum.total
    obtain ⟨s,vt⟩ := plus v t
    obtain ⟨n,us⟩ := plus u s
    have ne := (quat_sphere w hi sa p ia aa bb cc vt us en).2.mp sq
    exact ⟨a,b,c,u,v,t,s,sa,p,ia,aa,bb,cc,vt,(ag_rows w am_refl am_refl ne).mp us⟩
  rintro ⟨a,b,c,u,v,t,s,sa,p,ia,aa,bb,cc,vt,us⟩
  exact (quat_sphere w hi sa p ia aa bb cc vt us en).2.mpr am_refl

#print axioms quat_square_minus_one
#print axioms quat_sphere
#print axioms quat_sphere_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
