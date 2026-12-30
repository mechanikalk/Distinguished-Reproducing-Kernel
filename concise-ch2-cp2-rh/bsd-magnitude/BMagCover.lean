import BMagBounds
import BMagPair
import BMagShift
import BMagPack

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

/-- With t fixed by the exceptional primes, use n = tk + 1 and
    s = t + 1. Its assigned index j = nd is at most (sx)² for k ≤ x,
    and its actual magnitude is at least d. Thus the cleared weight
    L/k fits under the single contribution sL |F(j)|/j. -/
theorem bmag_cover (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o) :
    ∃ s, rc_count Q e o s ∧ ¬ SameRow Q s o ∧
      BMagCover Q e o s (BSmSize Q e o (BUCoeff Q e o A B h)) := by
  obtain ⟨t,ht,nt,primes⟩ := bmag_primes w hA hB mask nh
  obtain ⟨s,ts⟩ := (an_group w).reversible.toProbeSum.total t e
  have hs := rc_succ ht ts
  have ns := roc_live w ht ts
  refine ⟨s,hs,ns,?_⟩
  intro x i m l r u v hx nx sx ii hl cover sl src dst
  have data := (bu_reading w hA hB mask).1
  have out := bmag_size_data w data
  have hr := count_mul w hs hl sl
  obtain ⟨_,_,xm⟩ := bmag_bounds w hs ns hx nx sx ii
  obtain ⟨left,right⟩ := bmag_clears w hs sl cover xm
  let R := fun k j => ∃ b n d, am_mul Q e o t k b ∧ IntrinsicSum Q b e n ∧
    BMagPair Q e o (BUCoeff Q e o A B h) n j d
  refine bmag_pack w (R := R) (bnp_part w (ba_ones w) hl) (bnp_part w out hr)
    (fun _ _ _ _ hit => bnp_count w hit) src dst ?_ ?_
  · intro k a hk nk kx read
    obtain ⟨ha,ka⟩ := bmag_ones w hl left k a hk nk kx read
    obtain ⟨b,hb,tk⟩ := cd_mul w ht hk
    obtain ⟨n,bn⟩ := (an_group w).reversible.toProbeSum.total b e
    have hn := rc_succ hb bn
    have nn := roc_live w hb bn
    have avoid : ∀ p, CountPrime Q e o p → CountDvd Q e o p n → ¬ CountDvd Q e o p t := by
      intro p hp pn pt
      exact bp_odd_one w hp (bhc_signed
        (cd_diff w hp.1 (count_one w) (cd_trans w pt ⟨k,hk,tk⟩) pn bn))
    obtain ⟨j,d,y,pair,jy,ny,ev⟩ := bmag_pair w hA hB mask nh primes hn nn avoid
    obtain ⟨_,_,hd,nd,c,hc,cd,_,_⟩ := id pair
    have hj := count_mul w hn hd nd
    have nj := aq_live w nd nn (fun do' => nn ((am_zero w cd).mpr (.inr do')))
    obtain ⟨z,hz,sk⟩ := cd_mul w hs hk
    have bk := ag_distrib w ts (aq_comm w tk (cd_axis w hk))
      (am_one_right w (cd_axis w hk)) (aq_comm w sk (cd_axis w hk))
    have nz := bds_harmonic_add w (bo_inside w)
      (divisor_within w (count_one w) nk ⟨k,hk,am_one_left⟩) bn bk
    have ni := within_trans w nz (be_mono w hs kx sk sx)
    have di := within_trans w
      (divisor_within w hd nn ⟨c,hc,aq_comm w cd (cd_axis w hd)⟩) ni
    have hi := count_mul w hs hx sx
    obtain ⟨q,_,nq⟩ := cd_mul w hn hi
    have jm := within_trans w (be_mono w hn di nd nq)
      (be_mono w hi ni (aq_comm w nq (cd_axis w hi)) ii)
    refine ⟨j,hj,nj,jm,⟨b,n,d,tk,bn,pair⟩,?_⟩
    intro f' jf
    obtain ⟨hf,g,jg,rule⟩ := bmag_rule w out (fun _ _ _ _ hit => hit.1)
      hr right j f' hj nj jm jf
    have dg := bmag_lower w data hj nj hd jy ny ev jg
    have hg := jg.1
    obtain ⟨p,_,ng⟩ := cd_mul w hn hg
    obtain ⟨q,_,zg⟩ := cd_mul w hz hg
    have jq := within_trans w (be_mono w hn dg nd ng)
      (be_mono w hg nz (aq_comm w ng (cd_axis w hg)) (aq_comm w zg (cd_axis w hg)))
    obtain ⟨l',_,ja⟩ := cd_mul w hj ha
    obtain ⟨r',_,rg⟩ := cd_mul w hr hg
    have aq := bhc_assoc w (aq_comm w (am_compose w sk ka sl) (cd_axis w ha)) zg rg
    exact be_order w hj nj ha hf ja (rule r' rg)
      (be_mono w ha jq (aq_comm w ja (cd_axis w ha)) aq)
  rintro k i j b ⟨_,_,_,tk,bn,one⟩ ⟨_,_,_,ti,cn,two⟩ jb
  exact (am_cancel w nt tk ti).mpr (rc_injective w bn cn (bmag_unique w data one two jb))

#print axioms bmag_cover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
