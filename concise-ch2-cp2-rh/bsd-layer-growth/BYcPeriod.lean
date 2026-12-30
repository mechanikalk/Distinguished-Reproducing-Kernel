import BYcStep
import BYcRatio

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

/-- Follow the prime factors of one period. Its survivor count,
    the signed gain and the cost all use the same prime steps. -/
theorem byc_period (w : rw_marked Q e o f M D P) {R₀ : Prop}
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hN : rc_count Q e o N) (hl : rc_count Q e o l) (cover : BACovers Q e o N l)
    (hk : rc_count Q e o k) (hz : Aligned Q e z)
    (initial : BOScan Q e o (BSpSlice Q e o (BSmSize Q e o G) l) o N v)
    (base : BYcRate Q e o G l b N e z k R₀)
    (ij : IntrinsicSum Q i e j) (ij' : am_mul Q e o i j α) (aa : IntrinsicSum Q α α β)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) :
    ∀ φ, (∀ p, CountPrime Q e o p → CountDvd Q e o p t →
      ¬ CountDvd Q e o p h ∧ Within Q e o j p ∧ Within Q e o β p ∧
      ∃ u, BUCoeff Q e o A B h p u ∧ IntrinsicSum Q u i o) →
    BOScan Q e o (BSpRough Q e o t (BAOnes Q e)) o t φ →
    ∃ a x y, rc_count Q e o a ∧ ¬ SameRow Q a o ∧ rc_count Q e o x ∧ ¬ SameRow Q x o ∧
      rc_count Q e o y ∧ ¬ SameRow Q y o ∧ BYbRatio Q e o t φ a ∧ BYcRatio Q e o t a x y ∧
      BYcPass Q e o A B h i t l b N z k v x y R₀ := by
  have hh := ((bu_mask w hA hB).2 h mask).1
  have hi := (bo_layer w (bu_reading w hA hB mask).1 path).1
  have he := count_one w
  have ne := am_one_live w
  refine count_prime_induction w ht nt (fun t => ∀ φ, (∀ p, CountPrime Q e o p → CountDvd Q e o p t →
      ¬ CountDvd Q e o p h ∧ Within Q e o j p ∧ Within Q e o β p ∧
      ∃ u, BUCoeff Q e o A B h p u ∧ IntrinsicSum Q u i o) →
    BOScan Q e o (BSpRough Q e o t (BAOnes Q e)) o t φ →
    ∃ a x y, rc_count Q e o a ∧ ¬ SameRow Q a o ∧ rc_count Q e o x ∧ ¬ SameRow Q x o ∧
      rc_count Q e o y ∧ ¬ SameRow Q y o ∧ BYbRatio Q e o t φ a ∧ BYcRatio Q e o t a x y ∧
      BYcPass Q e o A B h i t l b N z k v x y R₀) ?_ ?_
  · intro t te φ _ scan
    have hc := count_move w he (am_rev te)
    have nc := fun to' => ne (am_trans (am_rev te) to')
    have me := bge_scan_one w hc nc scan te
    refine ⟨e,e,e,he,ne,he,ne,he,ne,?_,?_,byc_pass_unit w hh nh path initial base te⟩
    · intro u v x y tt tu ee mx
      have ux := am_congr w tt ee te te
      have vy := am_congr w tu mx (am_trans te (am_rev me)) ux
      exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr vy⟩
    intro u v a j r tt tu ev ee jj
    have je := am_congr w ee am_one_left am_refl am_refl
    have uj := am_congr w tt ee te te
    have vj := am_congr w tu ee te (am_trans uj je)
    have ar := am_congr w ev jj (am_rev je) vj
    exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr ar⟩
  intro p t s hp ht nt old prod φ good scan
  have ts : CountDvd Q e o t s := ⟨p,hp.1,aq_comm w prod (cd_axis w ht)⟩
  obtain ⟨m,prev⟩ := bo_exists w (bsp_rough_data w (ba_ones w) ht nt) (rc_null am_refl) ht
  have hm := (bmo_hits w prev).1
  obtain ⟨a,x,y,ha,na,hx,nx,hy,ny,rat,rat',pass⟩ := old m
    (fun q hq qt => good q hq (cd_trans w qt ts)) prev
  have step := bop_density w hp ht nt prod prev scan
  rcases cd_decide w hp.1 ht with hit|miss
  · obtain ⟨a',ha',pa⟩ := cd_mul w hp.1 ha
    obtain ⟨x',hx',px⟩ := cd_mul w hp.1 hx
    obtain ⟨y',hy',py⟩ := cd_mul w hp.1 hy
    exact ⟨a',x',y',ha',aq_live w pa hp.2.1 na,hx',aq_live w px hp.2.1 nx,
      hy',aq_live w py hp.2.1 ny,byb_ratio_step w ht hm ha rat hp prod hp.1 hp.1
        (.inl ⟨am_refl,am_refl⟩) (step.1 hit) pa,
      byc_ratio_step (i:=i) w ht ha hx hy rat' hp prod hp.1 hp.1
        (.inl ⟨am_refl,am_refl,am_refl⟩) pa px py,
      byc_step w hA hB mask nh hi hN hl cover hk hz ht hx hy pass hp prod hp.1
        (.inl ⟨am_refl,am_refl⟩) px py⟩
  obtain ⟨ph,⟨u,hu,ju⟩,βp,f₀,fp,neg⟩ := good p hp ⟨t,ht,prod⟩
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨n,hn,np⟩ := (rc_cases hp.1).resolve_left hp.2.1
  obtain ⟨q,pq⟩ := plus p e
  have hq := rc_succ hp.1 pq
  obtain ⟨d,ud⟩ := plus u e
  have hd := rc_succ hu ud
  have di := defect_assoc w ud (an_swap w ij) (an_swap w ju)
  obtain ⟨r,qi⟩ := plus q i
  have hr := count_add w hq hi qi
  have nr := fun ro => roc_live w hp.1 pq (ro_proper w (roc_nonnegative w hq)
    (roc_nonnegative w hi) ((ag_rows w am_refl am_refl ro).mp qi)).1
  obtain ⟨a',ha',qa⟩ := cd_mul w hq ha
  obtain ⟨x',hx',rx⟩ := cd_mul w hr hx
  obtain ⟨y',hy',dy⟩ := cd_mul w hd hy
  exact ⟨a',x',y',ha',aq_live w qa (roc_live w hp.1 pq) na,hx',aq_live w rx nr nx,
    hy',aq_live w dy (roc_live w hu ud) ny,
    byb_ratio_step w ht hm ha rat hp prod hn hq (.inr ⟨np,pq⟩) (step.2 miss n np) qa,
    byc_ratio_step w ht ha hx hy rat' hp prod hq hd (.inr ⟨pq,di,qi,hi,j,α,β,ij,ij',aa,βp⟩) qa rx dy,
    byc_step w hA hB mask nh hi hN hl cover hk hz ht hx hy pass hp prod hd
      (.inr ⟨miss,ph,di,q,f₀,pq,qi,fp,neg⟩) rx dy⟩

#print axioms byc_period
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
