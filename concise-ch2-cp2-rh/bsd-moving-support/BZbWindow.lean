import BZbNonunit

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

variable {a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ x₂ y₂ z₂ : X}
variable {F₄ G₄ H₄ : X → X → X → X → X → Prop}

variable {F₅ G₅ : X → X → X → X → X → X → Prop}

variable {C' D' t₁ s₁ i₁ j₁ u₁ v₁ : X}
variable {P₄ R₄ S₄ T₄ U₄ V₄ : X → X → X → X → X → Prop}

/-- Keep only n ≥ 2 missing every prime in r and satisfying both
    restrictions on the actual last weight. Test the middle scan there. -/
def BZbWindow (Q : X → X → Prop) (e o r : X) (G : X → X → Prop) : Prop :=
  ∀ k, rc_count Q e o k → ¬ SameRow Q k o → ∃ b, rc_count Q e o b ∧
    ∀ n a c d s z x y v, rc_count Q e o n → ¬ SameRow Q n o → ¬ SameRow Q n e →
      Within Q e o b n →
      (∀ p, CountPrime Q e o p → CountDvd Q e o p n → ¬ CountDvd Q e o p r) →
      BLWeight Q e o G n c → rc_count Q e o c → Within Q e o k c →
      am_mul Q e o k c d → Within Q e o d v → rc_count Q e o a → IntrinsicSum Q a e n →
      BOScan Q e o (BLRest Q e o G (BLWeight Q e o G) n) o a s →
      BOTotal Q e o (BLIndex Q) n z → IntrinsicSum Q s x z →
      am_mul Q e o k x y → am_mul Q e o n n v → Box Q e o y v

/-- The progression 1 modulo rg survives both exclusions simultaneously. -/
theorem bzb_avoid (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (hg : rc_count Q e o g) (rg : am_mul Q e o r g t)
    (con : CongruentCount Q e o t n e) :
    (∀ p, CountPrime Q e o p → CountDvd Q e o p n → ¬ CountDvd Q e o p r) ∧
    (∀ p, CountPrime Q e o p → CountDvd Q e o p n → ¬ CountDvd Q e o p g) := by
  have avoid : ∀ p, CountPrime Q e o p → CountDvd Q e o p n → ¬ CountDvd Q e o p t := by
    intro p hp pn pt
    have pe := residue_dvd_transport w hp.1 (crt_restrict w hp.1 hp.2.1 pt con) pn
    obtain ⟨a,ha,pa⟩ := pe
    exact hp.2.2.1 (factor_one w hp.1 ha pa).1
  exact ⟨fun p hp pn pr => avoid p hp pn (cd_trans w pr ⟨g,hg,rg⟩),
    fun p hp pn pg => avoid p hp pn (cd_trans w pg ⟨r,hr,aq_comm w rg (cd_axis w hg)⟩)⟩

/-- The first sums fill bounded gaps. Both weight restrictions hold at
    every sufficiently late member of a single progression for each k. -/
theorem bzb_window (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (nh : ¬ SameRow Q h o)
    (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o) :
    BOFades Q e o (BUCoeff Q e o A B h) i ↔ BZbWindow Q e o r G := by
  have src := (bu_reading w hA hB mask).1
  have data := (bo_layer w src path).2
  have unit := bk_unit w (bu_start am_refl am_refl) path
  obtain ⟨growth,small,first⟩ := bzb_nonunit w hA hB mask path nh
  refine (bfs_thin w src path).trans ?_
  constructor
  · intro thin k hk _
    obtain ⟨b,hb,middle⟩ := (bb_middle w data unit small).mp thin k hk
    refine ⟨b,hb,?_⟩
    intro n a c d s z x y v hn nn ne bn _ _ _ _ _ _ ha an mid idx sx kx sq
    exact middle n a s z x y v hn nn ne bn ha an mid idx sx kx sq
  intro test
  apply (bcv_class w data first).mpr
  intro k hk nk
  have coeff := bl_data w data
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨p,two⟩ := plus e e
  obtain ⟨j,hj,pk⟩ := cd_mul w (rc_succ (count_one w) two) hk
  have nj := aq_live w pk (ri_two_live w two) nk
  obtain ⟨b,hb,early⟩ := test j hj nj
  obtain ⟨d,hd,last⟩ := small j hj
  obtain ⟨l,hl,after⟩ := bb_middle_after w hb hd
  obtain ⟨g,hg,ng,good⟩ := growth j hj nj
  obtain ⟨t,ht,rg⟩ := cd_mul w hr hg
  refine ⟨e,t,count_one w,ht,aq_live w rg nr ng,l,hl,?_⟩
  intro n u y v hn nn ln con total ku sq
  obtain ⟨bn,dn,ne⟩ := after n ln
  obtain ⟨miss,avoid⟩ := bzb_avoid w hr hg rg con
  obtain ⟨a,ha,ae⟩ := (rc_cases hn).resolve_left nn
  obtain ⟨s,mid⟩ := bo_exists w (bl_rest_data w data coeff hn) (rc_null am_refl) ha
  obtain ⟨z,idx⟩ := (bo_sum_data w (bo_sum_data w (bl_index w))).1 n hn nn
  obtain ⟨c,gn⟩ := coeff.1 n hn nn
  obtain ⟨hc,low,_⟩ := (good n c hn nn avoid gn).2 ne
  obtain ⟨b',sc⟩ := plus s c
  obtain ⟨x,uc⟩ := plus u c
  have ut := bl_cut w data unit coeff (bl_reproduce w data unit) hn nn ne ha ae gn total mid idx sc
  have sx := az_rotate w sc (an_swap w uc) (an_swap w ut)
  obtain ⟨U,ju,_⟩ := am_total w (cd_axis w hj) u
  obtain ⟨C,jc,_⟩ := am_total w (cd_axis w hj) c
  obtain ⟨V,jx,_⟩ := am_total w (cd_axis w hj) x
  have high := last n c C v hn nn dn gn jc sq
  have both := early n a c C s z x V v hn nn ne bn miss gn hc low jc (bk_upper w high)
    ha ae mid idx sx jx sq
  exact bb_middle_half w two hk pk (bo_signed w (bo_sum_data w data) total)
    (count_mul w hn hn sq) ku ju (fun _ rr =>
      bq_box_diff w both high (ag_distrib w uc ju jc jx) rr)

#print axioms BZbWindow
#print axioms bzb_avoid
#print axioms bzb_window
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
