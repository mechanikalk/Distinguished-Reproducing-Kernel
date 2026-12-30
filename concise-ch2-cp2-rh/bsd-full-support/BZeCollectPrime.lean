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

/-- At a positive delay d, a charge y with y^J ≤ d^k and k+1=J
    satisfies y ≤ d. Multiplying both sides by corresponding further
    powers now preserves the estimate for the very same charge. -/
theorem bze_safe_more (w : rw_marked Q e o f M D P)
    (hu : rc_count Q e o u) (hb : rc_count Q e o b)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (hk : rc_count Q e o k) (kJ : IntrinsicSum Q k e J)
    (sj : IntrinsicSum Q s e j) (le : Within Q e o J j)
    (old : BZcSafe Q e o J k u d b) :
    BZcSafe Q e o j s u d b := by
  obtain ⟨y,z,r,ub,yz,dr,zr⟩ := old
  have hy := count_mul w hu hb ub
  have hr := bmo_count w hd dr
  obtain ⟨q,_,dq⟩ := cd_mul w hd hr
  have rq := be_mono w hr (be_pos w hd nd) (am_one_right w (cd_axis w hr))
    (aq_comm w dq (cd_axis w hr))
  have yd := bmo_order w hy hd hk kJ yz (rpow_succ dr kJ dq) (within_trans w zr rq)
  obtain ⟨l,hl,kl⟩ := bmo_loss_cancel w kJ sj le
  obtain ⟨x,yx,hx⟩ := bmo_pow w hy hl
  obtain ⟨v,dv,hv⟩ := bmo_pow w hd hl
  have hz := bmo_count w hy yz
  obtain ⟨a,_,zx⟩ := cd_mul w hz hx
  obtain ⟨c,_,rv⟩ := cd_mul w hr hv
  exact ⟨y,a,c,ub,rpow_add w yz yx (bp_swap w kl sj kJ) zx,rpow_add w dr dv kl rv,
    bmo_mul w hz hv zr (bmo_mono w hy hd yd yx dv) zx rv⟩

/-- The local exclusion is fixed before choosing the larger exponent.
    All three comparisons retain the same prime, displacement and radius. -/
theorem bze_primes (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (hu : rc_count Q e o u) :
    ∃ J, rc_count Q e o J ∧ BVOutside Q e o (fun p =>
      ¬ CountDvd Q e o p h ∧ ∀ s j, rc_count Q e o s → IntrinsicSum Q s e j →
        Within Q e o J j → ∀ a, BUCoeff Q e o A B h p a → BZcPrime Q e o j s u p a) := by
  obtain ⟨J,k,hk,kJ,all⟩ := bzc_primes w hA hB mask nh hu
  refine ⟨J,rc_succ hk kJ,bv_map all ?_⟩
  rintro p hp ⟨keep,good⟩
  refine ⟨keep,?_⟩
  intro s j _ sj le a pa
  obtain ⟨b,d,hb,box,pp,left,right,last⟩ := good a pa
  exact ⟨b,d,hb,box,pp,
    bze_safe_more w hu hb hp.1 hp.2.1 hk kJ sj le left,
    bze_safe_more w hu hp.1 (count_mul w hp.1 hp.1 pp) (aq_live w pp hp.2.1 hp.2.1)
      hk kJ sj le right,
    bze_safe_more w hu (count_one w) hp.1 hp.2.1 hk kJ sj le last⟩

#print axioms bze_safe_more
#print axioms bze_primes
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
