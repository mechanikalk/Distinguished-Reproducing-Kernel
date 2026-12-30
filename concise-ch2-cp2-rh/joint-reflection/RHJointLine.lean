import RHJointFaces

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}
variable {A B C E F G H I J N R T U V W Y Z : X}

/-- In the strip R < 4 with m ≥ 2, the skew part cannot vanish. -/
theorem joint_skew_live (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e t) (four : IntrinsicSum Q t t k)
    (mm : IntrinsicSum Q m m u) (uu : IntrinsicSum Q u u v)
    (rw : IntrinsicSum Q R W v) (low : WindowLe Q e o t m)
    (strip : ro_less Q e o R k) : ¬ SameRow Q W o := by
  obtain ⟨a,pa,ta⟩ := low
  obtain ⟨_,aa⟩ := (an_group w).reversible.toProbeSum.total a a
  have ku := raq_medial w ta ta four aa mm
  have pt := ro_add w (ro_unit w).1 (ro_unit w).1 two
  have pm := ro_add w pt pa ta
  have ru := gap_raise w (ro_add w pa pa aa) ku strip
  exact fun wo => ro_strict w (gap_raise w (ro_add w pm pm mm) uu ru)
    ((rc_add_zero w wo).mp rw)

/-- The joint observation, the self-adjoint shift, and the line.
    H and J are the two parts of the same centered parameter.
    The radius eliminates the exceptional cubic pair. Positivity
    eliminates the vanishing of J. -/
theorem joint_line (w : rw_marked Q e o f M D P) (kval : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lval : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e t) (three : IntrinsicSum Q t e n)
    (four : IntrinsicSum Q t t k)
    (rs : Aligned Q e s) (sa : IntrinsicSum Q s a e) (ad : IntrinsicSum Q a d s)
    (db : am_star Q e o d b) (dm : am_mul Q e o d b m)
    (dz : am_mul Q e o d d z) (dh : IntrinsicSum Q d b H) (bj : IntrinsicSum Q b J d)
    (hr : NormAt Q e o H R) (jw : NormAt Q e o J W)
    (mm : IntrinsicSum Q m m u) (uu : IntrinsicSum Q u u v)
    (low : WindowLe Q e o t m) (strip : ro_less Q e o R k) :
    (¬ SameRow Q J o) ∧
    (hs_match K L d b b d ↔ am_star Q e o z z) ∧
    (am_star Q e o z z ↔ Critical Q e o s) := by
  obtain ⟨_,_,rw,y,p,q,zy,yp,jh,np,wr⟩ := joint_parts w db dm dz dh bj hr jw mm uu
  have live := joint_skew_live w two four mm uu rw low strip
  refine ⟨fun jo => live ((norm_zero w jw).mpr jo),⟨?_,joint_fixed w kval lval
    (hs_pair_product w db dz)⟩,?_⟩
  · intro both
    exact (joint_reversal w kval lval two three db dm dz zy both).resolve_right
      (fun bad => joint_exclude w two three four low bad.2)
  have line := residual_line w rs sa ad db dh
  constructor
  · intro fixed
    have same := am_star_congr w zy fixed am_refl
    have po := (an_group w).cancel yp ((an_group w).reversible.toProbeSum.zero
      (ra_origin w) y).2 (am_rev same)
    have ro := ((am_zero w wr).mp ((norm_zero w np).mpr po)).resolve_left live
    exact line.mp ((norm_zero w hr).mp ro)
  intro crit
  have po := (am_zero w jh).mpr (.inr (line.mpr crit))
  exact am_star_move w zy am_refl ((rc_add_zero w po).mp yp)

#print axioms joint_skew_live
#print axioms joint_line
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
