import BPzLower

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

/-- Twice the smaller of the two signed contributions, with their actual
    gap weights. Quantifying over every bound a for the scaled signed total
    gives exactly the test at its magnitude, since the magnitude is attained. -/
def BPzLoss (Q : X → X → Prop) (e o : X) (G : X → X → Prop) : Prop :=
  ∀ k, rc_count Q e o k → ¬ SameRow Q k o → ∃ b, rc_count Q e o b ∧
    ∀ n l g v x y t s a r z, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n →
      rc_count Q e o l → ¬ SameRow Q l o → BACovers Q e o n l →
      BPzWeight Q e o G n l n g → BOTotal Q e o (BODiv Q e o G) n v →
      am_mul Q e o k g x → am_mul Q e o k v y → am_mul Q e o l n t →
      am_mul Q e o t n s → rc_count Q e o a → Box Q e o y a →
      am_mul Q e o l a r → IntrinsicSum Q s r z → Within Q e o x z

theorem bpz_loss (w : rw_marked Q e o f M D P) (bound : BPzBound Q e o G) :
    BPzLoss Q e o G := by
  intro k hk nk
  obtain ⟨b,hb,late⟩ := bound k hk nk
  refine ⟨b,hb,?_⟩
  intro n l g v x y t s a r z hn nn bn hl nl cover weight _ kg _ ln tn ha _ la sr
  exact within_trans w (late n l g x t s hn nn bn hl nl cover weight kg ln tn)
    ⟨r,count_mul w hl ha la,sr⟩

/-- When the signed total fades, its own quadratic bound supplies a
    in the loss test. Both estimates use one common endpoint. -/
theorem bpz_recover (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (thin : BOThin Q e o (BODiv Q e o G)) (loss : BPzLoss Q e o G) :
    BPzBound Q e o G := by
  intro k hk nk
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨p,two⟩ := plus e e
  have hp := rc_succ (count_one w) two
  have np := ri_two_live w two
  obtain ⟨j,hj,pk⟩ := cd_mul w hp hk
  have nj := aq_live w pk np nk
  obtain ⟨b,hb,read⟩ := thin j hj nj
  obtain ⟨c,hc,late⟩ := loss j hj nj
  obtain ⟨d,bc⟩ := plus b c
  refine ⟨d,count_add w hb hc bc,?_⟩
  intro n l g x t s hn nn dn hl nl cover weight kg ln tn
  obtain ⟨v,total⟩ := bo_exists w (bo_sum_data w (bo_repeat_data w data)) (rc_null am_refl) hn
  obtain ⟨y,jv,_⟩ := am_total w (cd_axis w hj) v
  obtain ⟨a,ha,square⟩ := cd_mul w hn hn
  have box := read n v y a hn nn (within_trans w ⟨c,hc,bc⟩ dn) total jv square
  obtain ⟨m,jg,_⟩ := am_total w (cd_axis w hj) g
  obtain ⟨z,ss⟩ := plus s s
  have mz := late n l g v m y t s a s z hn nn (within_trans w ⟨b,hb,an_swap w bc⟩ dn)
    hl nl cover weight total jg jv ln tn ha box (bhc_assoc w ln square tn) ss
  obtain ⟨_,lv,_⟩ := am_total w (cd_axis w hl) v
  obtain ⟨_,_,_,other,hg,_⟩ := bpz_read w data hn hl cover total lv
  have hs := count_mul w (count_mul w hl hn ln) hn tn
  exact be_order w hp np
    (count_mul w hk hg (am_move w kg am_refl (bpz_weight w data hn weight other) am_refl))
    hs (bhc_assoc w pk kg jg) ((ri_double w two).mpr ss) mz

/-- Opposite signs may cancel at each endpoint in different proportions.
    This is the exact cost of passing from the signed test to the mean
    of the magnitudes of the same prefixes. -/
theorem bpz_joint (w : rw_marked Q e o f M D P) (data : BOData Q e o G) :
    (BPzSmall Q e o G ↔ BPzBound Q e o G) ∧
    (BPzSmall Q e o G ↔ BOThin Q e o (BODiv Q e o G) ∧ BPzLoss Q e o G) ∧
    (BPzSmall Q e o G → BOThin Q e o G) := by
  refine ⟨⟨bpz_upper w data,bpz_lower w data⟩,⟨?_,?_⟩,bpz_before w data⟩
  · intro small
    have bound := bpz_upper w data small
    exact ⟨bpz_after w data bound,bpz_loss w bound⟩
  rintro ⟨thin,loss⟩
  exact bpz_lower w data (bpz_recover w data thin loss)

#print axioms BPzLoss
#print axioms bpz_loss
#print axioms bpz_recover
#print axioms bpz_joint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
