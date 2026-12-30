import AbcPatternLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f d g r t v x y z : X}

/-- If a column reaches t, its complement fits in 2t. If both y
    and z fall short of t, their own sum fits in 2t. -/
theorem abc_width_pair (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (hz : rc_count Q e o z) (ht : rc_count Q e o t)
    (xy : IntrinsicSum Q x y r) (rz : IntrinsicSum Q r z v)
    (tt : IntrinsicSum Q t t d) (dt : IntrinsicSum Q d t g) (vg : Within Q e o v g) :
    (∃ p, IntrinsicSum Q x y p ∧ Within Q e o p d) ∨
    (∃ p, IntrinsicSum Q x z p ∧ Within Q e o p d) ∨
    (∃ p, IntrinsicSum Q y z p ∧ Within Q e o p d) := by
  have plus := (an_group w).reversible.toProbeSum.total
  have bound {a b : X} (ha : rc_count Q e o a) (ab : IntrinsicSum Q a b v)
      (tb : Within Q e o t b) : Within Q e o a d := by
    refine (abc_order w ha (count_add w ht ht tt)).resolve_right ?_
    rintro ⟨i,hi,ni,di⟩
    obtain ⟨j,hj,tj⟩ := tb
    obtain ⟨k,ij⟩ := plus i j
    have nk : ¬ SameRow Q k o := fun ko => ni (ro_proper w (roc_nonnegative w hi)
      (roc_nonnegative w hj) ((ag_rows w am_refl am_refl ko).mp ij)).1
    exact read_no_back w ⟨k,count_add w hi hj ij,nk,raq_medial w di tj dt ij ab⟩ vg
  rcases abc_order w ht hz with tz|⟨j,hj,_,zj⟩
  · exact .inl ⟨r,xy,bound (count_add w hx hy xy) rz tz⟩
  rcases abc_order w ht hy with ty|⟨i,hi,_,yi⟩
  · obtain ⟨p,xz⟩ := plus x z
    have py := an_swap w (az_rotate w (an_swap w xy) xz rz)
    exact .inr (.inl ⟨p,xz,bound (count_add w hx hz xz) py ty⟩)
  obtain ⟨p,yz⟩ := plus y z
  obtain ⟨k,ij⟩ := plus i j
  exact .inr (.inr ⟨p,yz,k,count_add w hi hj ij,raq_medial w yi zj yz ij tt⟩)

#print axioms abc_width_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
