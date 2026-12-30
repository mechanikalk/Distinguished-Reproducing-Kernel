import RHAnchorCell
import RHSixList
import RHWordCube

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a d p x y z : X}
variable {K L : X → X → X → Prop}

/-- Squaring the two primitive sixth roots gives two distinct
    nonidentity cube roots of unity, even after identifying row names. -/
theorem anchor_roots (w : rw_marked Q e o f M D P) :
    ∃ p q, hs_cube Q e o p e ∧ hs_cube Q e o q e ∧
      (¬ SameRow Q p e) ∧ (¬ SameRow Q q e) ∧ ¬ SameRow Q p q := by
  obtain ⟨u,v,pair⟩ := sixth_pair w
  obtain ⟨n,en,_⟩ := (an_group w).inverse e
  obtain ⟨p,up,_⟩ := (an_group w).inverse u
  obtain ⟨q,vq,_⟩ := (an_group w).inverse v
  obtain ⟨_,_,_,_,_,counts⟩ := six_counts w
  obtain ⟨_,qe,_,pe,_,_,_,_,_,_,pq,_⟩ := sixth_distinct w counts pair en up vq
  have cu := sixth_cube w pair en
  have cv := sixth_cube w (sixth_reverse w pair) en
  exact ⟨p,q,hs_cube_product w cv cv (sixth_square w (sixth_reverse w pair) up) (sign_unit w en),
    hs_cube_product w cu cu (sixth_square w pair vq) (sign_unit w en),pe,qe,pq⟩

/-- Rotate d = 1 + a by a nonidentity cube root p. The point b
    with 1 + b = d p gives the same compact output. If the partner
    output is also unchanged, the two readings force b = -a. -/
theorem anchor_rotated (w : rw_marked Q e o f M D P)
    (k : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (xy : ap_value Q e o x y a) (ea : IntrinsicSum Q e a d)
    (dz : hs_cube Q e o d z) (nd : ¬ SameRow Q d o) (kz : K x y z)
    (same : ∀ b, K b e z → ∃ t, L x y t ∧ L b e t)
    (root : hs_cube Q e o p e) (ne : ¬ SameRow Q p e) :
    ∃ j b, am_mul Q e o d p j ∧ IntrinsicSum Q e b j ∧ IntrinsicSum Q a b o := by
  have g := an_group w
  obtain ⟨rd,rz⟩ := cube_input w dz
  obtain ⟨j,dj,_⟩ := am_total w rd p
  obtain ⟨b,eb⟩ := g.reversible.onto e j
  have cube := hs_cube_product w dz root dj (am_one_right w rz)
  have be := ap_scalar w (az_diff_axis w am_unit (cube_input w cube).1 eb)
  obtain ⟨r,jj,jr⟩ := cube
  have kb := (k b e z).mpr ⟨b,be,j,r,eb,jj,jr⟩
  have hit : hs_match K L x y b e := ⟨⟨z,kz,kb⟩,same b kb⟩
  obtain ⟨t,two⟩ := g.reversible.toProbeSum.total e e
  obtain ⟨_,three⟩ := g.reversible.toProbeSum.total t e
  refine ⟨j,b,dj,eb,?_⟩
  rcases hs_match_ambiguity w two three xy be (hs_match_tables k l hit) with ab|other
  · have jd := g.single eb ((ag_rows w am_refl ab am_refl).mp ea)
    exact (ne ((am_cancel w nd dj (am_one_right w rd)).mpr jd)).elim
  exact other.1

/-- The compact zero level is the only level on which the partner
    is constant. At a nonzero level both distinct rotations would
    have to give the same additive inverse, contradicting cancellation. -/
theorem anchor_flat (w : rw_marked Q e o f M D P)
    (k : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (x y : X) :
    Links K x y ↔ ∀ u v, (∃ z, K x y z ∧ K u v z) → ∃ t, L x y t ∧ L u v t := by
  have zero := (hs_links_cells w k l).1 x y
  constructor
  · rintro h u v ⟨z,kz,kv⟩
    have zo := ac_compact_unique w ((k x y z).mp kz) ((k x y o).mp (zero.mp h))
    obtain ⟨a,xy,az⟩ := (k x y z).mp kz
    obtain ⟨b,uv,bz⟩ := (k u v z).mp kv
    have ba := an_unique w ((ac_shift_zero w bz).mp zo) ((ac_shift_zero w az).mp zo)
    exact (hs_value_cells w k l xy (ap_compat w uv am_refl am_refl ba)).2
  intro same
  obtain ⟨a,xy,_⟩ := ap_total w x y
  obtain ⟨z,az,_⟩ := ac_shift_total w xy.1
  have kz := (k x y z).mpr ⟨a,xy,az⟩
  obtain ⟨d,r,ea,dd,dr⟩ := az
  have dz : hs_cube Q e o d z := ⟨r,dd,dr⟩
  rcases ro_cases w d with h|nd
  · exact zero.mpr ((k x y o).mpr
      ((ac_move w am_refl am_refl ((hs_cube_zero w dz).mpr h)).1 ((k x y z).mp kz)))
  obtain ⟨p,q,cp,cq,pe,qe,pq⟩ := anchor_roots w
  have flat (b : X) (kb : K b e z) := same b e ⟨z,kz,kb⟩
  obtain ⟨i,b,di,eb,ab⟩ := anchor_rotated w k l xy ea dz nd kz flat cp pe
  obtain ⟨j,c,dj,ec,ac⟩ := anchor_rotated w k l xy ea dz nd kz flat cq qe
  have ij := (an_group w).single ((ag_rows w am_refl (an_unique w ab ac) am_refl).mp eb) ec
  exact (pq ((am_cancel w nd di dj).mpr ij)).elim

/-- Contact can be recognized from output coincidences alone.
    Taking the opposite first argument preserves every coincidence
    in the level of (x,y) exactly when that level is zero. -/
theorem anchor_level (s : rax_solution Q e K L) (x y : X) :
    Links K x y ↔ ∀ u v n m, (∃ z, K x y z ∧ K u v z) →
      hs_half K x n → hs_half K u m → ∃ z, K n y z ∧ K m v z := by
  obtain ⟨o,_,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
  have half := hs_group_opposite w k l
  apply Iff.trans (anchor_flat w k l x y)
  constructor
  · intro h u v n m hit xn um
    exact (hs_shared_inverse w k l ((half x n).mp xn) ((half u m).mp um)).mpr (h u v hit)
  intro h u v hit
  obtain ⟨n,xn,_⟩ := (an_group w).inverse x
  obtain ⟨m,um,_⟩ := (an_group w).inverse u
  exact (hs_shared_inverse w k l xn um).mp
    (h u v n m hit ((half x n).mpr xn) ((half u m).mpr um))

#print axioms anchor_roots
#print axioms anchor_rotated
#print axioms anchor_flat
#print axioms anchor_level
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
