import BYdPeak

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

/-- Retain the exact location in the three-total argument of byd_peak. -/
theorem byp_peak (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hk : rc_count Q e o k) (kk : IntrinsicSum Q k k r) (rr : IntrinsicSum Q r r s)
    (hb : rc_count Q e o b) (bc : IntrinsicSum Q b e c) (cd : IntrinsicSum Q c e d)
    (dj : IntrinsicSum Q d e j) (jn : Within Q e o j n)
    (nx : F n x) (big : ¬ Box Q e o x s) :
    ∃ a y, rc_count Q e o a ∧ ¬ SameRow Q a o ∧ Within Q e o b a ∧
      Within Q e o a n ∧ (SameRow Q a n ∨ IntrinsicSum Q a e n ∨
        ∃ m, IntrinsicSum Q a e m ∧ IntrinsicSum Q m e n) ∧
      BOTotal Q e o F a y ∧ ¬ Box Q e o y k := by
  obtain ⟨t,ht,jt⟩ := jn
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨l,bt⟩ := plus b t
  obtain ⟨a,ct⟩ := plus c t
  obtain ⟨m,dt⟩ := plus d t
  have la := bp_swap w bc ct bt
  have am := bp_swap w cd dt ct
  have mn := bp_swap w dj jt dt
  have hl := count_add w hb ht bt
  have ha := rc_succ hl la
  have hm := rc_succ ha am
  have hn := rc_succ hm mn
  have ba : Within Q e o b a := within_trans w ⟨t,ht,bt⟩ ⟨e,count_one w,la⟩
  have bm := within_trans w ba ⟨e,count_one w,am⟩
  have sum := bo_sum_data w data
  obtain ⟨u,au⟩ := bo_exists w sum (rc_null am_refl) ha
  obtain ⟨v,mv⟩ := bo_exists w sum (rc_null am_refl) hm
  obtain ⟨y,ny⟩ := bo_exists w sum (rc_null am_refl) hn
  rcases bhw_box w (bo_signed w sum au) hk with bu|nu
  · rcases bhw_box w (bo_signed w sum mv) hk with bv|nv
    · rcases bhw_box w (bo_signed w sum ny) hk with by'|neq
      · obtain ⟨g,mg⟩ := bo_exists w data (rc_null am_refl) hm
        obtain ⟨h,nh⟩ := bo_exists w data (rc_null am_refl) hn
        have bg := bq_box_diff w bv bu (an_swap w (bk_next w sum ha am au mg mv)) kk
        have bh := bq_box_diff w by' bv (an_swap w (bk_next w sum hm mn mv nh ny)) kk
        exact (big (bq_box_diff w bh bg (an_swap w (bk_next w data hm mn mg nx nh)) rr)).elim
      exact ⟨n,y,hn,roc_live w hm mn,within_trans w bm ⟨e,count_one w,mn⟩,
        bo_inside w,.inl am_refl,ny,neq⟩
    exact ⟨m,v,hm,roc_live w ha am,bm,⟨e,count_one w,mn⟩,.inr (.inl mn),mv,nv⟩
  exact ⟨a,u,ha,roc_live w hl la,ba,
    within_trans w ⟨e,count_one w,am⟩ ⟨e,count_one w,mn⟩,.inr (.inr ⟨m,am,mn⟩),au,nu⟩

#print axioms byp_peak
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
