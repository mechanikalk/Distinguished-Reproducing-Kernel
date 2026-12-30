import BYbFresh
import BYbRatio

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

/-- The factor a/t is built along the actual prime steps. At a new
    prime it gains (p+1)/p. The remaining count m certifies t³ ≤ ma². -/
theorem byb_period (w : rw_marked Q e o f M D P) {R₀ : Prop}
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (hJ : rc_count Q e o J) (nJ : ¬ SameRow Q J o) (Jb : IntrinsicSum Q J e b)
    (hk : rc_count Q e o k) (hz : Aligned Q e z)
    (base : BYbRate Q e o (BUCoeff Q e o A B h) e z k b N R₀)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) :
    ∀ m, BSpAvoid Q e o h t →
      (∀ p, CountPrime Q e o p → CountDvd Q e o p t →
        ∀ y, BUCoeff Q e o A B h p y → SameRow Q y o) →
      BOScan Q e o (BSpRough Q e o t (BAOnes Q e)) o t m →
      ∃ a, rc_count Q e o a ∧ ¬ SameRow Q a o ∧ BYbRatio Q e o t m a ∧
        ∀ d u v, am_mul Q e o t t d → am_mul Q e o t z u → am_mul Q e o a k v →
          BYbRate Q e o (BSpRough Q e o t (BUCoeff Q e o A B h)) d u v b N R₀ := by
  have data := (bu_reading w hA hB mask).1
  have he := count_one w
  have ne := am_one_live w
  refine count_prime_induction w ht nt (fun t => ∀ m, BSpAvoid Q e o h t →
      (∀ p, CountPrime Q e o p → CountDvd Q e o p t →
        ∀ y, BUCoeff Q e o A B h p y → SameRow Q y o) →
      BOScan Q e o (BSpRough Q e o t (BAOnes Q e)) o t m →
      ∃ a, rc_count Q e o a ∧ ¬ SameRow Q a o ∧ BYbRatio Q e o t m a ∧
        ∀ d u v, am_mul Q e o t t d → am_mul Q e o t z u → am_mul Q e o a k v →
          BYbRate Q e o (BSpRough Q e o t (BUCoeff Q e o A B h)) d u v b N R₀) ?_ ?_
  · intro t te m _ _ scan
    have hc := count_move w he (am_rev te)
    have nc := fun to' => ne (am_trans (am_rev te) to')
    have me := bge_scan_one w hc nc scan te
    refine ⟨e,he,ne,?_,?_⟩
    · intro u v x y tt tu ee mx
      have ux := am_congr w tt ee te te
      have vy := am_congr w tu mx (am_trans te (am_rev me)) ux
      exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr vy⟩
    intro d u v tt tz ek
    have hd := count_mul w hc hc tt
    have same : BOAgree Q e o (BSpRough Q e o t (BUCoeff Q e o A B h)) (BUCoeff Q e o A B h) := by
      rintro n x y hn nn (⟨no,_⟩|⟨_,read⟩) hit
      · exact (no (fun q hq qn qt => bsp_avoid_unit w n q hq qn (cd_move w qt am_refl te))).elim
      exact data.2.2 n n x y hn nn am_refl read hit
    exact byb_repeat w data same hk hz hc hd (aq_live w tt nc nc) he
      (am_one_right w (cd_axis w hd)) (am_move w ek (am_rev te) am_refl am_refl) tz base
  intro p i s hp hi ni old pi' m clean zeros scan
  have is' : CountDvd Q e o i s := ⟨p,hp.1,aq_comm w pi' (cd_axis w hi)⟩
  obtain ⟨x,prev⟩ := bo_exists w (bsp_rough_data w (ba_ones w) hi ni) (rc_null am_refl) hi
  have hx := (bmo_hits w prev).1
  obtain ⟨a,ha,na,ratio,rate⟩ := old x
    (fun q hq qi => clean q hq (cd_trans w qi is'))
    (fun q hq qi => zeros q hq (cd_trans w qi is')) prev
  have step := bop_density w hp hi ni pi' prev scan
  obtain ⟨l,hl,ii⟩ := cd_mul w hi hi
  obtain ⟨r,iz,_⟩ := am_total w (cd_axis w hi) z
  obtain ⟨g,hg,ak⟩ := cd_mul w ha hk
  have earlier := rate l r g ii iz ak
  have ar := am_closed w iz hz
  obtain ⟨d,hd,pp⟩ := cd_mul w hp.1 hp.1
  rcases cd_decide w hp.1 hi with hit|miss
  · obtain ⟨c,hc,pa⟩ := cd_mul w hp.1 ha
    refine ⟨c,hc,aq_live w pa hp.2.1 na,byb_ratio_step w hi hx ha ratio hp pi' hp.1 hp.1
      (.inl ⟨am_refl,am_refl⟩) (step.1 hit) pa,?_⟩
    intro D₀ u v ss su cv
    exact byb_repeat w (bsp_rough_data w data hi ni) (bsp_rough_dup w data hp hi pi' hit)
      hg ar hp.1 hd (aq_live w pp hp.2.1 hp.2.1) hl (aq_quad w pi' pi' pp ii ss)
      (bhc_assoc w pa ak cv) (bhc_assoc w pi' iz su) earlier
  obtain ⟨j,hj,jp⟩ := (rc_cases hp.1).resolve_left hp.2.1
  obtain ⟨q,pq⟩ := (an_group w).reversible.toProbeSum.total p e
  have hq := rc_succ hp.1 pq
  obtain ⟨c,hc,qa⟩ := cd_mul w hq ha
  refine ⟨c,hc,aq_live w qa (roc_live w hp.1 pq) na,byb_ratio_step w hi hx ha ratio hp pi'
    hj hq (.inr ⟨jp,pq⟩) (step.2 miss j jp) qa,?_⟩
  intro D₀ u v ss su cv
  have ps : CountDvd Q e o p s := ⟨i,hi,pi'⟩
  obtain ⟨y,py'⟩ := data.1 p hp.1 hp.2.1
  exact byb_fresh w hA hB mask hi ni hp miss (clean p hp ps)
    (bu_move w py' am_refl (zeros p hp ps y py')) pi' pp ii (aq_quad w pi' pi' pp ii ss)
    hJ nJ Jb hg ar pq (bhc_assoc w qa ak cv) (bhc_assoc w pi' iz su) earlier

#print axioms byb_period
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
