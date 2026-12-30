import BYuForce
import BYuFind
import BYuTransfer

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

/-- Every layer must produce a signed excess on this interval or
    the original coefficient has a negative column by the indicated
    square cutoff. Constants D and R do not depend on the layer. -/
def BYuChoice (Q : X → X → Prop) (e o A B h t D R : X) : Prop :=
  ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
    ∀ k x u l a m N, rc_count Q e o k → rc_count Q e o x → ¬ SameRow Q x o →
      am_mul Q e o R k u → IntrinsicSum Q u e l → am_mul Q e o l l a →
      Within Q e o a x → am_mul Q e o D x m → am_mul Q e o m m N →
      (∃ n z r v, rc_count Q e o n ∧ ¬ SameRow Q n o ∧ Within Q e o x n ∧ Within Q e o n m ∧
        BOTotal Q e o G n z ∧ am_mul Q e o n n r ∧ am_mul Q e o k r v ∧ ¬ Box Q e o z v) ∨
      ∃ p, BYuPower Q e o A B h t N p

theorem byu_choice (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hh : rc_count Q e o h)
    (ht : rc_count Q e o t) (th : am_mul Q e o t h g) (ng : ¬ SameRow Q g o)
    (hc : rc_count Q e o c) (nc : ¬ SameRow Q c o)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (move : BYuMove Q e o A B h g c d) :
    ∃ α β, rc_count Q e o α ∧ ¬ SameRow Q α o ∧ rc_count Q e o β ∧
      ¬ SameRow Q β o ∧ BYuChoice Q e o A B h t α β := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨p,two⟩ := plus e e
  obtain ⟨s,gs⟩ := plus g e
  have hp := rc_succ (count_one w) two
  have np := ri_two_live w two
  have hg := count_mul w ht hh th
  obtain ⟨a,ha,sp⟩ := cd_mul w (rc_succ hg gs) hp
  obtain ⟨b,hb,pa⟩ := cd_mul w hp ha
  obtain ⟨r,hr,pb⟩ := cd_mul w hp hb
  obtain ⟨α,hα,bc⟩ := cd_mul w hb hc
  obtain ⟨β,hβ,rd⟩ := cd_mul w hr hd
  have nb := aq_live w pa np (aq_live w sp (roc_live w hg gs) np)
  have nα := aq_live w bc nb nc
  refine ⟨α,β,hα,nα,hβ,aq_live w rd (aq_live w pb np nb) nd,?_⟩
  intro i G path k x u l a' m N hk hx nx βk ue ll ax αx mm
  have hm := count_mul w hα hx αx
  have nm := aq_live w αx nα nx
  have data := (bo_layer w (bu_data w (bu_law w hA hB hh)) path).2
  rcases byu_find w data hx hk hm with small|large
  · obtain ⟨H,step,transfer⟩ := move i G path
    have out := (bo_layer w (bu_data w (bu_law w hA hB hg)) step).2
    obtain ⟨z,total⟩ := (bo_sum_data w (bo_sum_data w out)).1 m hm nm
    obtain ⟨y,hy,cx⟩ := cd_mul w hc hx
    obtain ⟨j,hj,dk⟩ := cd_mul w hd hk
    have by' := bhc_assoc w bc cx αx
    have ym := be_mono w hy (be_pos w hb nb) (am_one_right w (cd_axis w hy))
      (aq_comm w by' (cd_axis w hy))
    have xy := be_mono w hx (be_pos w hc nc) (am_one_right w (cd_axis w hx))
      (aq_comm w cx (cd_axis w hx))
    have cap := transfer x m k y j hx nx hk cx dk small m z hm nm ym (bo_inside w) total
    exact .inr (byu_force w hA hB hh ht th ng step two gs sp pa pb hy
      (aq_live w cx nc nx) hj (bhc_assoc w rd dk βk) ue ll (within_trans w ax xy) by' mm total cap)
  exact .inl large

#print axioms BYuChoice
#print axioms byu_choice
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
