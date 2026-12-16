import SignedLabelMove
import SignedProjection
import SignedScale
import SignedReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L U V : X → X → X → Prop} {R S T : X → X → Prop}
variable {sign : Bool} {a' b' c' d' i' j' k' l' u' v' x' y' z' : X}

/-- Generate the increment of a homogeneous translation from its value
    at the origin. Adding a vector at infinity leaves the increment
    unchanged. Rescaling the input rescales the increment. -/
def hs_increment (Q : X → X → Prop) (e o : X) (sign : Bool) (y s v a x b z : X) :=
  ∀ J : X → X → X → X → Prop, J e o s v →
    (∀ a x b z c t d u, J a x b z → hs_pair Q e o sign c t e y o →
      IntrinsicSum Q a c d → IntrinsicSum Q x t u → J d u b z) →
    (∀ a x b z l i j k m, J a x b z → am_mul Q e o l a i →
      am_mul Q e o l x j → am_mul Q e o l b k → am_mul Q e o l z m → J i j k m) →
    J a x b z

theorem hs_chart_level (w : rw_marked Q e o f M D P)
    (ra : Aligned Q e a) (xy : ap_value Q e o x y c) (ct : hs_sign Q o sign c t)
    (at' : IntrinsicSum Q a t q) : hs_pair Q e o sign a x e y q :=
  ⟨e,a,c,t,am_star_one,am_one_right w ra,xy,ct,at'⟩

theorem hs_infty_total (w : rw_marked Q e o f M D P) (sign : Bool) (y v : X) :
    ∃ s, hs_pair Q e o sign s v e y o := by
  obtain ⟨c,p,_⟩ := ap_total w v y
  obtain ⟨t,ct⟩ := hs_sign_total w sign c
  obtain ⟨s,ts,_⟩ := (an_group w).inverse t
  exact ⟨s,hs_chart_level w (az_diff_axis w (hs_sign_axis w p.1 ct) (am_null w) ts)
    p ct (an_swap w ts)⟩

theorem hs_at_origin (w : rw_marked Q e o f M D P) (sign : Bool) (y : X) :
    hs_pair Q e o sign e o e y e := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have so : hs_sign Q o sign o o := by
    cases sign with
    | true => exact am_refl
    | false => exact (zero o).1
  exact hs_chart_level w am_unit (ap_zero w y) so (zero e).2

/-- Split an arbitrary representative as a multiple of the origin
    plus a vector at infinity. No nonzero condition on the level. -/
theorem hs_chart_split (w : rw_marked Q e o f M D P)
    (h : hs_pair Q e o sign a x e y q) :
    ∃ t, hs_pair Q e o sign t x e y o ∧ IntrinsicSum Q q t a := by
  have g := an_group w
  have zero := g.reversible.toProbeSum.zero g.origin
  have rq := hs_axis w h
  obtain ⟨t,qt⟩ := g.reversible.onto q a
  obtain ⟨b,tail⟩ := hs_total w sign (az_diff_axis w rq (hs_args w h).1 qt) am_unit x y
  obtain ⟨u,qb⟩ := g.reversible.toProbeSum.total q b
  have head := hs_first w (hs_at_origin w sign y) (am_one_right w rq)
    (am_zero_right w rq) (am_one_right w rq)
  have uq := hs_unique w (hs_add w head tail qt (zero x).1 qb) h
  exact ⟨t,(hs_zero w tail).mp (g.cancel qb (zero q).2 uq),qt⟩

/-- The generated graph is exactly the chart level times the seed. -/
theorem hs_increment_iff (w : rw_marked Q e o f M D P)
    (h : hs_pair Q e o sign a x e y q) :
    hs_increment Q e o sign y s v a x b z ↔ am_mul Q e o q s b ∧ am_mul Q e o q v z := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  constructor
  · intro inc
    have out : ∃ r, hs_pair Q e o sign a x e y r ∧ am_mul Q e o r s b ∧ am_mul Q e o r v z := by
      refine inc (fun i j k m => ∃ r, hs_pair Q e o sign i j e y r ∧
        am_mul Q e o r s k ∧ am_mul Q e o r v m)
        ⟨e,hs_at_origin w sign y,am_one_left,am_one_left⟩ ?_ ?_
      · rintro i j k m c t d u ⟨r,lev,rk,rm⟩ hor ic jt
        exact ⟨r,hs_add w lev hor ic jt (zero r).2,rk,rm⟩
      rintro i j k m l i' j' k' l' ⟨r,lev,rk,rm⟩ li lj lk lm
      obtain ⟨u,lr,_⟩ := am_total w (ad_axis w li) r
      exact ⟨u,hs_first w lev li lj lr,am_compose w lr rk lk,am_compose w lr rm lm⟩
    obtain ⟨r,lev,rb,rz⟩ := out
    have rq := hs_unique w lev h
    exact ⟨am_move w rb rq am_refl am_refl,am_move w rz rq am_refl am_refl⟩
  rintro ⟨qs,qv⟩ J seed add scale
  obtain ⟨t,hor,qt⟩ := hs_chart_split w h
  have rq := hs_axis w h
  exact add q o b z t x a x (scale e o s v q q o b z seed
    (am_one_right w rq) (am_zero_right w rq) qs qv) hor qt (zero x).1

theorem hs_increment_total (w : rw_marked Q e o f M D P) (sign : Bool)
    (y s v : X) (ra : Aligned Q e a) (x : X) :
    ∃ b z, hs_increment Q e o sign y s v a x b z := by
  obtain ⟨q,h⟩ := hs_total w sign ra am_unit x y
  obtain ⟨b,qb,_⟩ := am_total w (hs_axis w h) s
  obtain ⟨z,qz,_⟩ := am_total w (hs_axis w h) v
  exact ⟨b,z,(hs_increment_iff w h).mpr ⟨qb,qz⟩⟩

theorem hs_increment_quiet (w : rw_marked Q e o f M D P) (ra : Aligned Q e a)
    (hor : hs_pair Q e o sign s v e y o) (inc : hs_increment Q e o sign y s v a x b z) :
    hs_pair Q e o sign b z e y o := by
  obtain ⟨q,h⟩ := hs_total w sign ra am_unit x y
  obtain ⟨qs,qv⟩ := (hs_increment_iff w h).mp inc
  exact hs_first w hor qs qv (am_zero_right w (hs_axis w h))

/-- The same increment at the translated point gives the inverse by
    subtraction, including on the hyperplane at infinity. -/
theorem hs_increment_back (w : rw_marked Q e o f M D P)
    (hor : hs_pair Q e o sign s v e y o)
    (ab : IntrinsicSum Q a b c) (xz : IntrinsicSum Q x z u) (ra : Aligned Q e a)
    (inc : hs_increment Q e o sign y s v a x b z) :
    hs_increment Q e o sign y s v c u b z := by
  intro J seed add scale
  exact add a x b z b z c u (inc J seed add scale) (hs_increment_quiet w ra hor inc) ab xz

theorem hs_increment_undo (w : rw_marked Q e o f M D P)
    (hor : hs_pair Q e o sign s v e y o)
    (ab : IntrinsicSum Q a b c) (xz : IntrinsicSum Q x z u)
    (ra : Aligned Q e a) (rc : Aligned Q e c) :
    hs_increment Q e o sign y s v a x b z ↔ hs_increment Q e o sign y s v c u b z := by
  refine ⟨hs_increment_back w hor ab xz ra,?_⟩
  intro inc
  obtain ⟨q,h⟩ := hs_total w sign ra am_unit x y
  have tail := hs_increment_quiet w rc hor inc
  have eq := hs_add w h tail ab xz ((an_group w).reversible.toProbeSum.zero (ra_origin w) q).2
  exact (hs_increment_iff w h).mpr ((hs_increment_iff w eq).mp inc)

/-- Given a target, subtract the increment computed at the target.
    It is also the forward increment of the resulting preimage. -/
theorem hs_chart_preimage (w : rw_marked Q e o f M D P)
    (hor : hs_pair Q e o sign s v e y o) (rc : Aligned Q e c) (u : X) :
    ∃ a x b z, Aligned Q e a ∧ IntrinsicSum Q a b c ∧ IntrinsicSum Q x z u ∧
      hs_increment Q e o sign y s v c u b z ∧ hs_increment Q e o sign y s v a x b z := by
  have g := an_group w
  obtain ⟨b,z,inc⟩ := hs_increment_total w sign y s v rc u
  obtain ⟨a,ba⟩ := g.reversible.onto b c
  obtain ⟨x,zx⟩ := g.reversible.onto z u
  have ra := az_diff_axis w (hs_args w (hs_increment_quiet w rc hor inc)).1 rc ba
  exact ⟨a,x,b,z,ra,an_swap w ba,an_swap w zx,inc,
    (hs_increment_undo w hor (an_swap w ba) (an_swap w zx) ra rc).mpr inc⟩

#print axioms hs_increment
#print axioms hs_chart_level
#print axioms hs_infty_total
#print axioms hs_at_origin
#print axioms hs_chart_split
#print axioms hs_increment_iff
#print axioms hs_increment_total
#print axioms hs_increment_quiet
#print axioms hs_increment_back
#print axioms hs_increment_undo
#print axioms hs_chart_preimage
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
