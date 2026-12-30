import BYmPrefix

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

/-- If a times the number of primes through t fits in r, the same
    square bound gains a factor a on this part of the prime sum. -/
theorem bym_pay (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hm : rc_count Q e o m) (hk : rc_count Q e o k) (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (test : ∀ i u, rc_count Q e o i → ¬ SameRow Q i o → Smaller Q e o i n →
      BOTotal Q e o F i u → BEBox Q e o m k i u)
    (tn : Within Q e o t n) (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o)
    (tally : BOScan Q e o (BFsKeep Q o (CountPrime Q e o) (BAOnes Q e)) o t l)
    (ha : rc_count Q e o a)
    (al : am_mul Q e o a l d) (dr : Within Q e o d r)
    (ma : am_mul Q e o a m j)
    (abs : BOScan Q e o (BSmSize Q e o (BLAt Q e o F
      (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (BAOnes Q e)) n)) o t v) :
    BEBox Q e o j k n v := by
  have hl : rc_count Q e o l := by
    refine bsz_div_scan w ?_ tally
    rintro _ _ _ _ (⟨_,eq⟩|⟨_,eq⟩)
    · exact count_move w (count_one w) (am_rev eq)
    exact rc_null eq
  have hv := bsz_div_scan w (fun _ _ _ _ term => term.1) abs
  obtain ⟨q,hq,sq⟩ := cd_mul w hn hn
  obtain ⟨b,hb,kq⟩ := cd_mul w hk hq
  obtain ⟨y,hy,bl⟩ := cd_mul w hb hl
  obtain ⟨_,_,rm⟩ := cd_mul w hr hm
  obtain ⟨x,rmv,box⟩ := bym_prefix w data hm (rc_null am_refl) hk hn nn
    (fun i u hi ni lt obs => .inl (test i u hi ni lt obs)) tn hr rm
    sq kq (aq_comm w (am_zero_right w (cd_axis w hn)) (am_null w)) (am_zero_right w (cd_axis w hr)) ((rc_add_zero w am_refl).mpr am_refl)
    tally bl abs
  obtain ⟨_,_,mv⟩ := cd_mul w hm hv
  obtain ⟨u,hu,jv⟩ := cd_mul w (count_mul w ha hm ma) hv
  have av := bhc_assoc w ma mv jv
  have rv := bhc_assoc w rm mv rmv
  obtain ⟨α,_,ax⟩ := cd_mul w ha (count_mul w (count_mul w hr hm rm) hv rmv)
  obtain ⟨β,_,ay⟩ := cd_mul w ha hy
  obtain ⟨δ,_,rb⟩ := cd_mul w hr hb
  have db := am_compose w al (aq_comm w bl (cd_axis w hl)) ay
  have le := be_mono w hb dr (aq_comm w db (cd_axis w hb)) (aq_comm w rb (cd_axis w hb))
  exact ⟨u,q,b,jv,sq,kq,be_drop w hr nr hb (.inl hu) (packet_commute w av rv ax) rb
    (be_extent w le (bq_box_mul w (be_self w ha) box ax ay))⟩

#print axioms bym_pay
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
