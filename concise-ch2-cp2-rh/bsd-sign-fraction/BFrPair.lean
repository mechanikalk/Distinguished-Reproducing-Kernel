import BFrStage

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
variable {E₀ : X → Prop}

/-- A coprime peak can be chosen at the very endpoint where the
    original prefix at d times the distance is controlled. -/
theorem bfr_pair (w : rw_marked Q e o f M D P)
    (src : BOData Q e o R) (dst : BOData Q e o G)
    (small : BCrSmall Q e o (BSmSize Q e o R))
    (ctrl : BFrControl Q e o R G) (late : BFrTail Q e o R G)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (two : IntrinsicSum Q e e p) (pd : Within Q e o p d)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o) (peaks : BMdPeaks Q e o R k) :
    ∃ l, rc_count Q e o l ∧ ¬ SameRow Q l o ∧
      ∀ b, rc_count Q e o b → BFrStop Q e o R G b d k l := by
  obtain ⟨f',hf,nf,cap⟩ := ctrl
  obtain ⟨t,ht,_,tail⟩ := late
  obtain ⟨j,hj,tk⟩ := cd_mul w ht hk
  obtain ⟨c,fc⟩ := (an_group w).reversible.toProbeSum.total f' j
  have hc := count_add w hf hj fc
  have jc : Within Q e o j c := ⟨f',hf,an_swap w fc⟩
  have nc : ¬ SameRow Q c o := by
    intro co
    exact nf (ro_proper w (roc_nonnegative w hf) (roc_nonnegative w hj)
      ((ag_rows w am_refl am_refl co).mp fc)).1
  obtain ⟨q,hq,dd⟩ := cd_mul w hd hd
  obtain ⟨l,hl,cq⟩ := cd_mul w hc hq
  refine ⟨l,hl,aq_live w cq nc (aq_live w dd nd nd),?_⟩
  intro b hb
  have extend : ∀ n m v, rc_count Q e o n → rc_count Q e o m → ¬ SameRow Q m o →
      am_mul Q e o c m v → BFrCap Q e o R n m → BFrCap Q e o G n v := by
    intro n m v hn hm nm cm read i x y hi il ix vi
    obtain ⟨g,_,fm⟩ := cd_mul w hf hm
    have gv := be_mono w hm (show Within Q e o f' c from ⟨j,hj,fc⟩)
      (aq_comm w fm (cd_axis w hm)) (aq_comm w cm (cd_axis w hm))
    obtain ⟨z,_,gi⟩ := cd_mul w (count_mul w hf hm fm) hi
    exact within_trans w (cap n m g hn hm nm fm read i x z hi il ix gi)
      (be_mono w hi gv (aq_comm w gi (cd_axis w hi)) (aq_comm w vi (cd_axis w hi)))
  obtain ⟨r,hr,nr,high⟩ := bfr_stop w src dst small hc nc extend hd two pd dd cq hk nk hb
  have start : BFrStage Q e o R G b d k l r := by
    refine ⟨b,hb,?_⟩
    intro n hn
    rcases high n hn with hit|ok
    · exact .inl hit
    exact .inr (fun m x y hm _ => ok m x y hm)
  refine bfr_last w dst hd nd dd hc cq ht hk tk jc tail hb peaks
    (bfr_lower (C:=BFrStage Q e o R G b d k l) w (count_one w)
      (fun _ _ => bfr_stage w src dst hd nd dd hc cq ht hk nk tk jc tail hb two pd)
      ?_ (be_pos w hr nr) start)
  rintro s se ⟨a,ha,old⟩
  refine ⟨a,ha,?_⟩
  intro n hn
  rcases old n hn with hit|ok
  · exact .inl hit
  exact .inr (fun m x y hm am mn mx ey => ok m x y hm am mn mx
    (am_move w ey (am_rev se) am_refl am_refl))

#print axioms bfr_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
