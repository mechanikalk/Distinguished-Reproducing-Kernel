import OPShort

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

/-- Keep the divisor fixed. Over a gap of k norms, the cofactor
    gains exactly k copies of that divisor's adjoint. -/
theorem op_adjoint_step (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hg : Gaussian Q e o i g) (ng : ¬ SameRow Q g o) (gp : NormAt Q e o g p)
    (pk : am_mul Q e o p k d) (dv : IntrinsicSum Q d v z)
    (ga : am_mul Q e o g a v) (gb : am_mul Q e o g b z) :
    ∃ t j, am_star Q e o g t ∧ am_mul Q e o t k j ∧ IntrinsicSum Q a j b := by
  obtain ⟨t,gt,pg⟩ := gp
  obtain ⟨j,tk,_⟩ := am_total w (gaussian_axis w (gaussian_star w hi hg gt)) k
  obtain ⟨r,gr,_⟩ := am_total w (ad_axis w ga) j
  have gd := am_move w gr am_refl am_refl (am_rev (am_assoc w pg tk pk gr))
  obtain ⟨l,aj⟩ := (an_group w).reversible.toProbeSum.total a j
  obtain ⟨s,gl,_⟩ := am_total w (ad_axis w ga) l
  have sz := (an_group w).single (ag_distrib w aj ga gd gl) (an_swap w dv)
  have lb := (am_cancel w ng gl gb).mpr sz
  exact ⟨t,j,gt,tk,(ag_rows w am_refl am_refl lb).mp aj⟩

/-- Cancel the common factor in the Gaussian product, without
    identifying quotients that only have the same norm. -/
theorem op_factor_step (w : rw_marked Q e o f M D P)
    (ng : ¬ SameRow Q g o) (hh : Gaussian Q e o i h)
    (gh : am_mul Q e o g h r) (ga : am_mul Q e o g a v) :
    Divides Q e o i h a ↔ Divides Q e o i r v := by
  constructor
  · rintro ⟨u,hu,hu'⟩
    exact ⟨u,hu,am_compose w gh hu' ga⟩
  rintro ⟨u,hu,ru⟩
  obtain ⟨c,hc,_⟩ := am_total w (gaussian_axis w hh) u
  obtain ⟨l,gc,_⟩ := am_total w (ad_axis w gh) c
  have ca := (am_cancel w ng gc ga).mpr (am_rev (am_assoc w gh hc ru gc))
  exact ⟨u,hu,am_move w hc am_refl am_refl ca⟩

/-- Follow one edge g of a product gh back by k occurrences.
    The other edge survives exactly when its norm divides k.
    The factors may coincide or may themselves be products. -/
theorem op_nested (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hx : rc_count Q e o x) (xi : IntrinsicSum Q x i z)
    (hg : Gaussian Q e o i g) (hh : Gaussian Q e o i h)
    (gh : am_mul Q e o g h r) (rz : Divides Q e o i r z)
    (gp : NormAt Q e o g p) (hq : NormAt Q e o h q)
    (hk : rc_count Q e o k) (pk : am_mul Q e o p k d)
    (hy : rc_count Q e o y) (dy : IntrinsicSum Q d y x) (yi : IntrinsicSum Q y i v) :
    Divides Q e o i g v ∧ Divides Q e o i g z ∧
    ∀ a b, am_mul Q e o g a v → am_mul Q e o g b z →
      (∃ t j, am_star Q e o g t ∧ am_mul Q e o t k j ∧ IntrinsicSum Q a j b) ∧
      (Divides Q e o i h a ↔ CountDvd Q e o q k) := by
  have gz := divides_trans w hi ⟨h,hh,gh⟩ rz
  obtain ⟨s,hs,xx⟩ := cd_mul w hx hx
  obtain ⟨t,se⟩ := (an_group w).reversible.toProbeSum.total s e
  obtain ⟨_,_,pu⟩ := op_norm_dvd w hi gz gp (op_line w hi hx xx se xi).2.1
  have np : ¬ SameRow Q p o := fun po => roc_live w hs se ((am_zero w pu).mpr (.inl po))
  have ng : ¬ SameRow Q g o := fun go => np ((norm_zero w gp).mpr go)
  obtain ⟨_,gp',hp'⟩ := gaussian_norm w hi hg
  obtain ⟨_,hq',hq''⟩ := gaussian_norm w hi hh
  have hp := count_move w hp' (norm_unique w gp' gp)
  have cq := count_move w hq'' (norm_unique w hq' hq)
  have hd := count_mul w hp hk pk
  have gv := (op_repeat w hi hx xi hg gz gp hy hd dy yi).mpr ⟨k,hk,pk⟩
  refine ⟨gv,gz,?_⟩
  intro a b ga gb
  have hr := gaussian_mul w hi hg hh gh
  obtain ⟨n,rn,_⟩ := gaussian_norm w hi hr
  have pq := norm_mul w gp hq gh rn
  have step := op_repeat w hi hx xi hr rz rn hy hd dy yi
  refine ⟨op_adjoint_step w hi hg ng gp pk (az_rotate w dy yi xi) ga gb,
    (op_factor_step w ng hh gh ga).trans (step.trans ?_)⟩
  constructor
  · exact op_unscale w np cq pq pk
  rintro ⟨c,hc,qc⟩
  exact ⟨c,hc,am_compose w pq qc pk⟩

#print axioms op_adjoint_step
#print axioms op_factor_step
#print axioms op_nested
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
