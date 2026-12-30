import BFrStopCap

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

/-- Both first sums refer to the same pair of endpoints. -/
def BFrStop (Q : X → X → Prop) (e o : X) (R G : X → X → Prop) (b d k l : X) : Prop :=
  ∃ n m x y u v, rc_count Q e o n ∧ ¬ SameRow Q n o ∧ Within Q e o b n ∧
    am_mul Q e o d n m ∧ BOScan Q e o (BSmSize Q e o R) o n x ∧
    BOScan Q e o (BSmSize Q e o G) o m y ∧ am_mul Q e o k x u ∧ Within Q e o n u ∧
    am_mul Q e o l x v ∧ Within Q e o y v

/-- A cap of slope d t through d m, combined with t m ≤ P_R(m),
    puts P_G(d m) below c d² P_R(m). -/
theorem bfr_stop_hit (w : rw_marked Q e o f M D P)
    (dst : BOData Q e o G) (hc : rc_count Q e o c)
    (ctrl : ∀ n k l, rc_count Q e o n → rc_count Q e o k → ¬ SameRow Q k o →
      am_mul Q e o c k l → BFrCap Q e o R n k → BFrCap Q e o G n l)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (dd : am_mul Q e o d d q) (cq : am_mul Q e o c q l)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) (bm : Within Q e o b m)
    (first : BOScan Q e o (BSmSize Q e o R) o m x)
    (tm : am_mul Q e o t m y) (yx : Within Q e o y x)
    (dt : am_mul Q e o d t s) (dm : am_mul Q e o d m n)
    (cap : BFrCap Q e o R n s) : BFrStop Q e o R G b d k l := by
  have hx := (biv_seen w first (fun _ _ _ _ _ hit => hit.1)).1
  have hn := count_mul w hd hm dm
  have hs := count_mul w hd ht dt
  have hl := count_mul w hc (count_mul w hd hd dd) cq
  obtain ⟨z,second⟩ := bo_exists w (bmag_size_data w dst) (rc_null am_refl) hn
  obtain ⟨u,_,kx⟩ := cd_mul w hk hx
  obtain ⟨v,_,lx⟩ := cd_mul w hl hx
  obtain ⟨g,_,cs⟩ := cd_mul w hc hs
  obtain ⟨j,hj,sn⟩ := cd_mul w hs hn
  obtain ⟨a,_,cj⟩ := cd_mul w hc hj
  have ma := be_mono w hm (be_pos w ht nt) (am_one_right w (cd_axis w hm))
    (aq_comm w tm (cd_axis w hm))
  have xu := be_mono w hx (be_pos w hk nk) (am_one_right w (cd_axis w hx))
    (aq_comm w kx (cd_axis w hx))
  have za := ctrl n s g hn hs (aq_live w dt nd nt) cs cap n z a hn
    (bo_inside w) second (am_compose w cs sn cj)
  have ly := am_compose w cq (aq_quad w dt dm dd tm sn) cj
  exact ⟨m,n,x,z,u,v,hm,nm,bm,dm,first,second,kx,within_trans w ma (within_trans w yx xu),
    lx,within_trans w za (be_mono w hl yx ly lx)⟩

/-- For a fixed r, the first sum is eventually bounded by t m
    simultaneously for all m ≤ r t. Early endpoints use a finite cap,
    late ones use the original first-sum test at magnification r. -/
theorem bfr_stop_end (w : rw_marked Q e o f M D P)
    (src : BOData Q e o R) (small : BCrSmall Q e o (BSmSize Q e o R))
    (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o) :
    ∃ j, rc_count Q e o j ∧ ∀ t z m x y, rc_count Q e o t → Within Q e o j t →
      am_mul Q e o r t z → rc_count Q e o m → ¬ SameRow Q m o → Within Q e o m z →
      BOScan Q e o (BSmSize Q e o R) o m x → am_mul Q e o t m y → Within Q e o x y := by
  obtain ⟨u,hu,late⟩ := small r hr nr
  obtain ⟨j,hj,_,early⟩ := bfr_stop_early w src hu
  refine ⟨j,hj,?_⟩
  intro t z m x y ht jt rt hm nm mz first tm
  obtain ⟨i,hi,mi|ui⟩ := rc_distance w hm hu
  · exact early t ht jt m x y hm ⟨i,hi,mi⟩ first tm
  have hx := (biv_seen w first (fun _ _ _ _ _ hit => hit.1)).1
  have hz := count_mul w hr ht rt
  obtain ⟨a,_,rx⟩ := cd_mul w hr hx
  obtain ⟨s,_,mm⟩ := cd_mul w hm hm
  obtain ⟨v,_,zm⟩ := cd_mul w hz hm
  exact be_order w hr nr hx (count_mul w ht hm tm) rx (bhc_assoc w rt tm zm)
    (within_trans w (bk_upper w (late m x a s hm nm ⟨i,hi,ui⟩ first rx mm))
      (be_mono w hm mz mm (aq_comm w zm (cd_axis w hm))))

#print axioms BFrStop
#print axioms bfr_stop_hit
#print axioms bfr_stop_end
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
