import BZcBand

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


/-- Strip just the prime factors of t excluded by r, with repetitions.
    The resulting count has exactly the remaining prime divisors. -/
theorem bzc_strip (w : rw_marked Q e o f M D P) (hr : rc_count Q e o r)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) :
    ∃ a, rc_count Q e o a ∧ ¬ SameRow Q a o ∧ Within Q e o a t ∧
      ∀ q, CountPrime Q e o q →
        (CountDvd Q e o q a ↔ CountDvd Q e o q t ∧ ¬ CountDvd Q e o q r) := by
  refine count_prime_induction w ht nt (fun b =>
    ∃ a, rc_count Q e o a ∧ ¬ SameRow Q a o ∧ Within Q e o a b ∧
      ∀ q, CountPrime Q e o q →
        (CountDvd Q e o q a ↔ CountDvd Q e o q b ∧ ¬ CountDvd Q e o q r)) ?_ ?_
  · intro b be
    refine ⟨e,count_one w,am_one_live w,
      ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev be)⟩,?_⟩
    intro q hq
    exact ⟨fun qe => (bsp_avoid_unit w e q hq qe qe).elim,
      fun hit => cd_move w hit.1 am_refl be⟩
  rintro p b c hp hb nb ⟨a,ha,na,ab,old⟩ pb
  have bc : CountDvd Q e o b c := ⟨p,hp.1,aq_comm w pb (cd_axis w hb)⟩
  rcases cd_decide w hp.1 hr with pr|fresh
  · have nc := aq_live w pb hp.2.1 nb
    refine ⟨a,ha,na,within_trans w ab (divisor_within w hb nc bc),?_⟩
    intro q hq
    constructor
    · intro qa
      obtain ⟨qb,skip⟩ := (old q hq).mp qa
      exact ⟨cd_trans w qb bc,skip⟩
    rintro ⟨qc,skip⟩
    exact (old q hq).mpr ⟨(count_euclid w hq hp.1 hb pb qc).resolve_left
      (fun qp => skip (cd_trans w qp pr)),skip⟩
  obtain ⟨d,hd,pa⟩ := cd_mul w hp.1 ha
  have ad : CountDvd Q e o a d := ⟨p,hp.1,aq_comm w pa (cd_axis w ha)⟩
  refine ⟨d,hd,aq_live w pa hp.2.1 na,be_mono w hp.1 ab pa pb,?_⟩
  intro q hq
  constructor
  · intro qd
    rcases count_euclid w hq hp.1 ha pa qd with qp|qa
    · exact ⟨cd_trans w qp ⟨b,hb,pb⟩,
        fun qr => fresh (cd_move w qr (bhc_prime w hq hp qp) am_refl)⟩
    obtain ⟨qb,skip⟩ := (old q hq).mp qa
    exact ⟨cd_trans w qb bc,skip⟩
  rintro ⟨qc,skip⟩
  rcases count_euclid w hq hp.1 hb pb qc with qp|qb
  · exact cd_trans w qp ⟨a,ha,pa⟩
  exact cd_trans w ((old q hq).mpr ⟨qb,skip⟩) ad

/-- Restricting the rough row to t is exactly the original row on
    a possibly smaller support that avoids r. -/
theorem bzc_rough (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) :
    ∃ a, rc_count Q e o a ∧ ¬ SameRow Q a o ∧ Within Q e o a t ∧ BSpAvoid Q e o r a ∧
      BOAgree Q e o (BFsKeep Q o (BFsInside Q e o t) (BSpRough Q e o r G))
        (BFsKeep Q o (BFsInside Q e o a) G) := by
  obtain ⟨a,ha,na,le,which⟩ := bzc_strip w hr ht nt
  refine ⟨a,ha,na,le,fun p hp pa => ((which p hp).mp pa).2,?_⟩
  intro n x y hn nn left right
  rcases right with ⟨inside,read⟩|⟨outside,yo⟩
  · have old : BFsInside Q e o t n :=
      fun p hp pn => ((which p hp).mp (inside p hp pn)).1
    have clean : BSpAvoid Q e o r n :=
      fun p hp pn => ((which p hp).mp (inside p hp pn)).2
    exact (bsp_rough_data w data hr nr).2.2 n n x y hn nn am_refl
      (left.resolve_right (fun no => no.1 old)).2 (.inr ⟨clean,read⟩)
  refine am_trans ?_ (am_rev yo)
  rcases left with ⟨old,⟨_,xo⟩|⟨clean,_⟩⟩|⟨_,xo⟩
  · exact xo
  · exact (outside (fun p hp pn => (which p hp).mpr ⟨old p hp pn,clean p hp pn⟩)).elim
  exact xo

/-- An excluded prime cannot occur in a least failing support.
    The two scans would already have the same total at a smaller count. -/
theorem bzc_least (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o) (hn : rc_count Q e o n)
    (least : BZbLeast Q e o m n e t (BSpRough Q e o r G)) :
    BSpAvoid Q e o r t := by
  obtain ⟨a,ha,na,le,clean,same⟩ := bzc_rough w data hr nr least.1 least.2.1
  refine (bsp_avoid_move w (count_bound_antisymm w le
    ((bds_bound w (.inl least.1) ha).resolve_left ?_))).mp clean
  intro small
  obtain ⟨u,x,et,read,bad⟩ := least.2.2.1
  have old := bzb_same_scan w (am_congr w et am_one_left am_refl am_refl) read
  have out := bfs_keep w data (bfs_inside w ha)
  obtain ⟨y,obs⟩ := bo_exists w (bo_sum_data w out) (rc_null am_refl) hn
  have xy := bo_forward w (bo_sum_data w out)
    (fun _ _ _ _ _ => bo_forward w out same) old obs
  have restore : BOTotal Q e o (BFsKeep Q o (BFsInside Q e o a) (BSpRough Q e o r G)) n y := by
    refine bqr_scan w ?_ obs
    intro j z _ _ _ run
    refine bqr_scan w ?_ run
    rintro d v _ _ _ (⟨inside,dv⟩|miss)
    · exact .inl ⟨inside,.inr ⟨fun p hp pd => clean p hp (inside p hp pd),dv⟩⟩
    exact .inr miss
  obtain ⟨b,l,z,my,sq,el,box⟩ := least.2.2.2 a a y ha na small am_one_left restore
  exact bad ⟨b,l,z,am_move w my am_refl (am_rev xy) am_refl,sq,el,box⟩

#print axioms bzc_strip
#print axioms bzc_rough
#print axioms bzc_least
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
