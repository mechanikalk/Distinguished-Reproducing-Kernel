import BYwScale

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

/-- Use a+c on the smaller source and a on the enlarged one. The
    first scale is multiplied by the largest r with r² ≤ p. -/
theorem byw_step (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hq : rc_count Q e o q) (hg : rc_count Q e o g) (hm : rc_count Q e o m)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (pq : ¬ CountDvd Q e o p q) (pm : ¬ CountDvd Q e o p m) (pm' : am_mul Q e o p m s)
    (root : BWnRoot Q e o p r)
    (ii : am_mul Q e o i i α) (ai : IntrinsicSum Q α i β) (be : IntrinsicSum Q β e k)
    (hk : rc_count Q e o k) (hc : rc_count Q e o c) (ha : rc_count Q e o a)
    (kl : am_mul Q e o k l δ) (rc : am_mul Q e o r c δ)
    (ac : IntrinsicSum Q a c b) (bl : Within Q e o b l)
    (prev : BYwScale Q e o G q g m b) : BYwScale Q e o G q g s a := by
  have src := (bu_reading w hA hB mask).1
  have data := (bo_layer w src path).2
  have fac := bsp_factor w hA hB ((bu_mask w hA hB).2 h mask).1 path
  have size := bmag_size_data w data
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨d,hd,pp⟩ := cd_mul w hp.1 hp.1
  obtain ⟨x,px⟩ := size.1 p hp.1 hp.2.1
  obtain ⟨y,dy⟩ := size.1 d hd (aq_live w pp hp.2.1 hp.2.1)
  obtain ⟨u,hu,rx⟩ := cd_mul w root.1 px.1
  obtain ⟨v,uy⟩ := plus u y
  have hv := count_add w hu dy.1 uy
  obtain ⟨e',_,kr⟩ := cd_mul w hk root.1
  obtain ⟨z,ve'⟩ := plus v e'
  have pz := byw_prime w hA hB mask path hp keep pp root px dy ii ai be kr rx uy ve'
  have hb := count_add w ha hc ac
  obtain ⟨f₁,_,pa⟩ := cd_mul w hp.1 ha
  obtain ⟨f₂,_,vb⟩ := cd_mul w hv hb
  have cheap := byw_price w hp.1 root hk hc ha hv kl rc kr ve' pz ac bl pa vb
  intro t j N z₁ ht nt st jj aj
  obtain ⟨M,hM,mt⟩ := cd_mul w hm ht
  have pj := bhc_assoc w pm' mt st
  obtain ⟨n,hn,mm⟩ := cd_mul w hM hM
  obtain ⟨T,hT,pn⟩ := cd_mul w hp.1 hn
  obtain ⟨η,hη,bM⟩ := cd_mul w hb hM
  obtain ⟨θ,_,re⟩ := cd_mul w root.1 hη
  obtain ⟨ξ,_,ve⟩ := cd_mul w hv hη
  obtain ⟨ρ,rr,rp⟩ := root.2.1
  have nr : ¬ SameRow Q r o := fun ro => am_one_live w (count_bound_antisymm w
    (within_trans w (root.2.2 e e (count_one w) am_one_left (be_pos w hp.1 hp.2.1))
      (show Within Q e o r o from ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr ro⟩))
    ⟨e,count_one w,((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1⟩)
  obtain ⟨U,hU,rt⟩ := cd_mul w root.1 ht
  obtain ⟨V,hV,rm⟩ := cd_mul w root.1 hM
  obtain ⟨W,hW,VV⟩ := cd_mul w hV hV
  have WT := be_mono w hn rp (aq_comm w (aq_quad w rm rm rr mm VV) (cd_axis w hn))
    (aq_comm w pn (cd_axis w hn))
  have first := prev U V W θ hU (aq_live w rt nr nt)
    (packet_commute w rt mt rm) VV (packet_commute w rm bM re)
  have joint := byw_join w data fac hq hg hm hp pq pm pm' pp hn pn
    (aq_quad w pj pj pp mm jj) px dy rx uy re ve
    (byw_more w hg hW hT WT (bo_inside w) first) (prev t M n η ht nt mt mm bM)
  have fM := am_compose w (aq_comm w pa (cd_axis w ha)) pj aj
  have zd := be_mono w hM cheap (aq_comm w fM (cd_axis w hM))
    (aq_comm w (am_compose w vb bM ve) (cd_axis w hM))
  exact byw_more w hg (count_mul w (count_mul w (count_mul w hp.1 hm pm') ht st)
    (count_mul w (count_mul w hp.1 hm pm') ht st) jj)
    (count_mul w hd hn (aq_quad w pj pj pp mm jj)) (bo_inside w) zd joint

#print axioms byw_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
