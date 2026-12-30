import BObWeightTriangle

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
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- The interpolation weights l and u add up to d. For
    v = l A + u B the doubled reading satisfies 2v + lz = (dz + u)z. -/
theorem bob_weight_mix (w : rw_marked Q e o f M D P)
    (hz : rc_count Q e o z) (hl : rc_count Q e o l) (hu : rc_count Q e o u)
    (lu : IntrinsicSum Q l u d) (dz : am_mul Q e o d z p)
    (pu : IntrinsicSum Q p u m) (tri : BCnT Q e o z B) (Az : IntrinsicSum Q A z B)
    (lA : am_mul Q e o l A a) (uB : am_mul Q e o u B b) (ab : IntrinsicSum Q a b v)
    (vv : IntrinsicSum Q v v h) (lz : am_mul Q e o l z k)
    (mz : am_mul Q e o m z j) : IntrinsicSum Q h k j := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨s,hs,zz⟩ := cd_mul w hz hz
  obtain ⟨x,AA⟩ := plus A A
  obtain ⟨y,BB⟩ := plus B B
  have sy := ba_triangle_double w zz tri BB
  have xs := bob_weight_lower w Az AA BB sy
  obtain ⟨X',lx,_⟩ := am_total w (cd_axis w hl) x
  obtain ⟨Y',uy,_⟩ := am_total w (cd_axis w hu) y
  have XY := bp_grid w ab ab vv (ag_distrib w AA lA lA lx) (ag_distrib w BB uB uB uy)
  obtain ⟨f',_,ls⟩ := cd_mul w hl hs
  obtain ⟨g',_,us⟩ := cd_mul w hu hs
  obtain ⟨r,_,uz⟩ := cd_mul w hu hz
  obtain ⟨t,_,ds⟩ := cd_mul w (count_add w hl hu lu) hs
  have fg := ad_right w grp lu ls us ds
  have tr := ad_right w grp pu (am_compose w dz zz ds) uz mz
  exact bp_swap w (ag_distrib w xs lx lz ls)
    (az_rotate w fg (ag_distrib w sy us uz uy) tr) XY

/-- Multiply the exact interpolation by the spacing and remove
    the common term l·dz. The remainder is l·u. -/
theorem bob_weight_product (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (hl : rc_count Q e o l) (hu : rc_count Q e o u)
    (hp : rc_count Q e o p) (dz : am_mul Q e o d z p)
    (pu : IntrinsicSum Q p u m) (yl : IntrinsicSum Q y l p)
    (my : am_mul Q e o m y b) (lu : am_mul Q e o l u a)
    (vv : IntrinsicSum Q v v g) (dv : am_mul Q e o d v c)
    (cc : IntrinsicSum Q c c h) (lz : am_mul Q e o l z k)
    (mz : am_mul Q e o m z j) (gk : IntrinsicSum Q g k j) : IntrinsicSum Q b a h := by
  have grp := an_group w
  have hm := count_add w hp hu pu
  obtain ⟨D',dG,_⟩ := am_total w (cd_axis w hd) g
  have dh := am_move w dG am_refl am_refl (grp.single (ag_distrib w vv dv dv dG) cc)
  obtain ⟨f',_,lp⟩ := cd_mul w hl hp
  obtain ⟨t,_,mp⟩ := cd_mul w hm hp
  obtain ⟨s,_,lm⟩ := cd_mul w hl hm
  have hf := ag_distrib w gk dh (packet_commute w lz dz lp) (packet_commute w mz dz mp)
  have bs := ag_distrib w yl my (aq_comm w lm (cd_axis w hm)) mp
  have fa := ag_distrib w pu lp lu lm
  obtain ⟨r,ba⟩ := grp.reversible.toProbeSum.total b a
  have rf := defect_assoc w ba (an_swap w fa) bs
  have rh := grp.cancel (an_swap w rf) (an_swap w hf) am_refl
  exact (ag_rows w am_refl am_refl rh).mp ba

#print axioms bob_weight_mix
#print axioms bob_weight_product
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
