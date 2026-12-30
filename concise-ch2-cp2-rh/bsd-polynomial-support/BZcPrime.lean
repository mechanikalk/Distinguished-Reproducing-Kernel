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


/-- The same seventh power covers the two steps at p. Its square
    covers the step at p². The coefficient estimate uses only
    u⁸ z² ≤ p and the fourth-power bound with multiplier z. -/
theorem bzc_prime_read (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hu : rc_count Q e o u) (ha : Whole Q e o a)
    (two : IntrinsicSum Q e e t) (three : IntrinsicSum Q t e g)
    (four : IntrinsicSum Q t t k) (seven : IntrinsicSum Q g k s)
    (eight : IntrinsicSum Q s e j)
    (ur : rpow_at Q e o u j ρ) (rp : Within Q e o ρ p)
    (zz : am_mul Q e o z z σ) (rs : am_mul Q e o ρ σ τ) (tp : Within Q e o τ p)
    (aa : am_mul Q e o a a b) (bb : am_mul Q e o b b v)
    (pp : am_mul Q e o p p i) (pi : am_mul Q e o p i c)
    (hz : rc_count Q e o z) (zc : am_mul Q e o z c m)
    (bound : Within Q e o v m) : BZcPrime Q e o j s u p a := by
  have hr := bmo_count w hu ur
  have hb := whole_square w ha aa
  have hv := count_mul w hb hb bb
  have hi := count_mul w hp.1 hp.1 pp
  have hc := count_mul w hp.1 hi pi
  have hm := count_mul w hz hc zc
  obtain ⟨l,hl,box,ll⟩ : ∃ l, rc_count Q e o l ∧ Box Q e o a l ∧
      am_mul Q e o l l b := by
    rcases ha with pos|⟨l,hl,neg⟩
    · exact ⟨a,pos,be_self w pos,aa⟩
    exact ⟨l,hl,⟨l,hl,bo_inside w,.inr neg⟩,bs_neg_sq w aa (an_swap w neg)⟩
  refine ⟨l,i,hl,box,pp,?_⟩
  have ge := (rc_add_step w two three).mp four
  have kk := (rc_add_step w ge (an_swap w seven)).mpr eight
  obtain ⟨d,six⟩ := (an_group w).reversible.toProbeSum.total g g
  have ds := (rc_add_step w ge six).mp seven
  obtain ⟨x,hx,cc⟩ := cd_mul w hc hc
  obtain ⟨y,hy,px⟩ := cd_mul w hp.1 hx
  have p1 := rpow_one w (cd_axis w hp.1)
  have p2 := rpow_add w p1 p1 two pp
  have p3 := rpow_add w p1 p2 (an_swap w three) pi
  have p6 := rpow_add w p3 p3 six cc
  have p7 := rpow_succ p6 ds px
  refine ⟨?_,?_,u,ρ,y,am_one_right w (cd_axis w hu),ur,p7,?_⟩
  · obtain ⟨f₁,_,ul⟩ := cd_mul w hu hl
    obtain ⟨f₂,h₂,vv⟩ := cd_mul w hv hv
    obtain ⟨f₃,_,rv⟩ := cd_mul w hr h₂
    obtain ⟨f₄,h₄,mm⟩ := cd_mul w hm hm
    obtain ⟨f₅,_,rm⟩ := cd_mul w hr h₄
    have l1 := rpow_one w (cd_axis w hl)
    have l2 := rpow_add w l1 l1 two ll
    have l4 := rpow_add w l2 l2 four bb
    have l8 := rpow_add w l4 l4 kk vv
    have low := be_mono w hr (be_both w hv hm bound vv mm) rv rm
    have tx := am_compose w rs (aq_quad w zc zc zz cc mm) rm
    exact ⟨f₁,f₃,y,ul,(rpow_product w ul ur l8).mpr rv,p7,within_trans w low
      (be_mono w hx tp (aq_comm w tx (cd_axis w hx)) (aq_comm w px (cd_axis w hx)))⟩
  · obtain ⟨r,_,up⟩ := cd_mul w hu hp.1
    obtain ⟨q,_,py⟩ := cd_mul w hp.1 hy
    obtain ⟨j₁,hj,rp'⟩ := cd_mul w hr hp.1
    obtain ⟨n,_,jn⟩ := cd_mul w hj hy
    obtain ⟨t₁,_,yy⟩ := cd_mul w hy hy
    have pc := divisor_within w hp.1 (aq_live w pi hp.2.1 (aq_live w pp hp.2.1 hp.2.1))
      ⟨i,hi,pi⟩
    have rx := within_trans w rp (within_trans w pc (count_square_bound w hc cc))
    have jy := be_mono w hp.1 rx (aq_comm w rp' (cd_axis w hp.1)) px
    exact ⟨r,n,t₁,up,(rpow_product w up ur (rpow_succ p7 eight py)).mpr
      (bhc_assoc w rp' py jn),(rpow_product w pp p7 p7).mpr yy,
      be_mono w hy jy (aq_comm w jn (cd_axis w hy)) yy⟩
  exact within_trans w rp (divisor_within w hp.1 (bmo_live w hp.2.1 p7) ⟨x,hx,px⟩)

/-- One finite exclusion covers the mask and both size thresholds.
    It is fixed before the prime and the observed coefficient. -/
theorem bzc_primes (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (hu : rc_count Q e o u) :
    ∃ j s, rc_count Q e o s ∧ IntrinsicSum Q s e j ∧
      BVOutside Q e o (fun p => ¬ CountDvd Q e o p h ∧ ∀ a,
        BUCoeff Q e o A B h p a → BZcPrime Q e o j s u p a) := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨t,two⟩ := plus e e
  obtain ⟨g,three⟩ := plus t e
  obtain ⟨k,four⟩ := plus t t
  obtain ⟨s,seven⟩ := plus g k
  obtain ⟨j,eight⟩ := plus s e
  have ht := rc_succ (count_one w) two
  have hg := rc_succ ht three
  have hk := count_add w ht ht four
  have hs := count_add w hg hk seven
  obtain ⟨q,hq,twelve⟩ := cd_mul w hk hg
  obtain ⟨z,hz,forty⟩ := cd_mul w hk hq
  obtain ⟨ρ,ur,hr⟩ := bmo_pow w hu (rc_succ hs eight)
  obtain ⟨σ,hσ,zz⟩ := cd_mul w hz hz
  obtain ⟨τ,hτ,rs⟩ := cd_mul w hr hσ
  obtain ⟨N,rt⟩ := plus ρ τ
  have hN := count_add w hr hτ rt
  obtain ⟨L',hL,nL,all⟩ := count_common_multiple w hN
  have hh := ((bu_mask w hA hB).2 h mask).1
  refine ⟨j,s,hs,eight,bv_map (bv_join w (bv_keep hh nh) (bv_keep hL nL)) ?_⟩
  rintro p hp ⟨keep,miss⟩
  obtain ⟨δ,hδ,_,Nd⟩ := (bds_bound w (.inl hp.1) hN).resolve_right
    (fun low => miss (all p hp.1 hp.2.1 low))
  have Np : Within Q e o N p := ⟨δ,hδ,Nd⟩
  refine ⟨keep,?_⟩
  intro a ab
  have ha := (bu_reading w hA hB mask).1.2.1 p a hp.1 hp.2.1 ab
  obtain ⟨b,aa,_⟩ := am_total w (am_star_axis w (whole_real w ha)) a
  have hb := whole_square w ha aa
  obtain ⟨v,_,bb⟩ := cd_mul w hb hb
  obtain ⟨i,hi,pp⟩ := cd_mul w hp.1 hp.1
  obtain ⟨c,hc,pi⟩ := cd_mul w hp.1 hi
  obtain ⟨m,_,zc⟩ := cd_mul w hz hc
  exact bzc_prime_read w hp hu ha two three four seven eight ur
    (within_trans w ⟨τ,hτ,rt⟩ Np) zz rs (within_trans w ⟨ρ,hr,an_swap w rt⟩ Np)
    aa bb pp pi hz zc
    (bza_quartic w hp hA hB mask keep ab aa bb two three four twelve forty pp pi zc)

#print axioms bzc_prime_read
#print axioms bzc_primes
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
