import BYbAlignBase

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
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- At a blank prime the first stride vanishes from the signed identity.
    The second stride at n + 1 = p² (i + 1) gives p² full copies of
    the old total at i. Its column multiplier contributes the third p. -/
theorem byb_align (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hp : CountPrime Q e o p) (pt : ¬ CountDvd Q e o p t)
    (ph : ¬ CountDvd Q e o p h) (blank : BUCoeff Q e o A B h p o)
    (prod : am_mul Q e o p t s) (pp : am_mul Q e o p p d) (cube : am_mul Q e o p d c)
    (hi : rc_count Q e o i) (ni : ¬ SameRow Q i o) (ij : IntrinsicSum Q i e j)
    (hn : rc_count Q e o n) (nr : IntrinsicSum Q n e r) (dj : am_mul Q e o d j r)
    (a₀ : BOTotal Q e o (BSpRough Q e o t (BUCoeff Q e o A B h)) n x)
    (a₁ : BOTotal Q e o (BSpRough Q e o t (BUCoeff Q e o A B h)) i y)
    (a₂ : BOTotal Q e o (BSpRough Q e o s (BUCoeff Q e o A B h)) n z)
    (cy : am_mul Q e o c y u) : IntrinsicSum Q x u z := by
  have hh := ((bu_mask w hA hB).2 h mask).1
  have data := (bu_reading w hA hB mask).1
  have src := bsp_rough_data w data ht nt
  have out := bsp_rough_data w data (count_mul w hp.1 ht prod) (aq_live w prod hp.2.1 nt)
  have ho : Whole Q e o o := .inl (rc_null am_refl)
  have filter := byb_align_filter w ht nt hp pt prod ho (bfs_column w hA hB hh hp ph blank).2
  have hj := rc_succ hi ij
  have nn : ¬ SameRow Q n o := by
    intro no
    have re := am_rev ((rc_add_zero w no).mp (an_swap w nr))
    have je := (factor_one w (count_mul w hp.1 hp.1 pp) hj
      (am_move w dj am_refl am_refl re)).2
    exact ni (rc_injective w ij ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 je)
  obtain ⟨l,hl,pj⟩ := cd_mul w hp.1 hj
  obtain ⟨k,hk,kl⟩ := (rc_cases hl).resolve_left (aq_live w pj hp.2.1 (roc_live w hi ij))
  have once := bk_stride w src hp.1 hp.2.1
  obtain ⟨v,mid⟩ := (bk_at_data w src hk).1 p hp.1 hp.2.1
  obtain ⟨a,first⟩ := (bk_at_data w src hn).1 p hp.1 hp.2.1
  obtain ⟨b,second⟩ := (bk_at_data w once hn).1 p hp.1 hp.2.1
  have py := byb_align_stride w src hp.1 hp.2.1 hi ij kl pj a₁ mid
  have pv := byb_align_stride w once hp.1 hp.2.1 hk kl nr (bhc_assoc w pp pj dj) mid second
  obtain ⟨g,q,m,pb,oa,xg,zq⟩ :=
    be_total w src out hp.1 hp.2.1 ho filter hn nn a₀ first second a₂
  have gu := am_congr w (am_compose w cube (am_compose w pp py pv) pb) cy am_refl am_refl
  have zm := (rc_add_zero w ((am_zero w oa).mpr (.inl am_refl))).mp zq
  exact (ag_rows w am_refl gu (am_rev zm)).mp xg

#print axioms byb_align
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
