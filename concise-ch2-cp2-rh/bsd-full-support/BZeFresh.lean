import BZdModel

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

/-- Partition a first multiplier as a b, with a avoiding r and b
    dividing r. A prime in b is used only once because repeating it
    in the first multiplier would leave its reading unchanged. -/
theorem bze_fresh (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (first : BZdFirst Q e o n j d t u y l G)
    (hr : rc_count Q e o r) :
    ∃ a b, rc_count Q e o a ∧ rc_count Q e o b ∧ am_mul Q e o a b t ∧
      BSpAvoid Q e o r a ∧ CountDvd Q e o b r := by
  refine count_prime_induction w first.1 first.2.1 (fun x => CountDvd Q e o x t →
    ∃ a b, rc_count Q e o a ∧ rc_count Q e o b ∧ am_mul Q e o a b x ∧
      BSpAvoid Q e o r a ∧ CountDvd Q e o b r) ?_ ?_ (cd_self w first.1)
  · intro x xe _
    exact ⟨e,e,count_one w,count_one w,am_move w am_one_left am_refl am_refl (am_rev xe),
      fun p hp pe => (bsp_avoid_unit w e p hp pe pe).elim,r,hr,am_one_left⟩
  rintro p x z hp hx _ ih px ⟨i,hi,zi⟩
  obtain ⟨q,hq,xi⟩ := cd_mul w hx hi
  have pq := bhc_assoc w px xi zi
  have xt : CountDvd Q e o x t := cd_trans w
    (show CountDvd Q e o x z from ⟨p,hp.1,aq_comm w px (cd_axis w hx)⟩) ⟨i,hi,zi⟩
  obtain ⟨a,b,ha,hb,ab,avoid,br⟩ := ih xt
  rcases cd_decide w hp.1 hr with pr|free
  · obtain ⟨v,_,nq⟩ := cd_mul w hn hq
    have new := (bzd_needed w hn first hp hq pq nq).2.1
    have bx : CountDvd Q e o b x := ⟨a,ha,aq_comm w ab (cd_axis w hb)⟩
    have bv : CountDvd Q e o b v := cd_trans w (cd_trans w bx ⟨i,hi,xi⟩)
      ⟨n,hn,aq_comm w nq (cd_axis w hq)⟩
    obtain ⟨m,hm,bm⟩ := br
    obtain ⟨g,hg,pg⟩ := (count_euclid w hp hb hm bm pr).resolve_left
      (fun pb => new (cd_trans w pb bv))
    obtain ⟨c,hc,pc⟩ := cd_mul w hp.1 hb
    exact ⟨a,c,ha,hc,packet_commute w pc ab px,avoid,
      g,hg,am_compose w (aq_comm w pc (cd_axis w hb)) pg bm⟩
  obtain ⟨c,hc,pc⟩ := cd_mul w hp.1 ha
  exact ⟨c,b,hc,hb,am_compose w pc ab px,(bsp_avoid_mul w hp ha pc free).mpr avoid,br⟩

/-- Any divisor above n^k contains more than k prime factors. Its
    factors are distinct because the multiplier is a first crossing. -/
theorem bze_length (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (hk : rc_count Q e o k)
    (first : BZdFirst Q e o n j d t u y l G)
    (ha : rc_count Q e o a) (div : CountDvd Q e o a t)
    (power : rpow_at Q e o n k v) (high : Smaller Q e o v a) :
    ∃ i, CountLength Q e o a i ∧ Smaller Q e o k i := by
  have na : ¬ SameRow Q a o := by
    obtain ⟨_,_,ab⟩ := div
    exact fun ao => first.2.1 ((am_zero w ab).mpr (.inl ao))
  obtain ⟨i,len⟩ := tally_exists w (length_weight w) ha na
  have hi := tally_output w (length_weight w) len
  have all : ∀ p, CountPrime Q e o p → CountDvd Q e o p a → Within Q e o p n := by
    intro p hp pa
    obtain ⟨b,hb,pb⟩ := cd_trans w pa div
    obtain ⟨z,_,nz⟩ := cd_mul w hn hb
    exact (bzd_needed w hn first hp hb pb nz).1
  obtain ⟨z,nz,az⟩ := bzd_cap w hn hi len all
  refine ⟨i,len,(bds_bound w (.inl hi) hk).resolve_right ?_⟩
  rintro ⟨g,hg,ig⟩
  obtain ⟨b,nb,hb⟩ := bmo_pow w hn hg
  have hz := bmo_count w hn nz
  obtain ⟨c,_,zb⟩ := cd_mul w hz hb
  have cv := rpow_unique w (rpow_add w nz nb ig zb) power
  have zv := be_mono w hz (be_pos w hb (bmo_live w nn nb))
    (am_one_right w (cd_axis w hz)) (am_move w zb am_refl am_refl cv)
  exact read_no_back w high (within_trans w az zv)

#print axioms bze_fresh
#print axioms bze_length
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
