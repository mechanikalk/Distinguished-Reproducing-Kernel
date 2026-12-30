import BXzGrid
import BXzChain
import BXzSupport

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

/-- The extra omissions on the initial coefficient occur before any
    divisor pass. Fading and independence use the two actual masks. -/
def BXzAgreement (Q : X → X → Prop) (e o A B h E J g r : X) : Prop :=
  (∀ p x y, CountPrime Q e o p → ¬ CountDvd Q e o p r →
    BUCount Q e o A B p x → BUCount Q e o E J p y → SameRow Q x y) ∧
  (∀ k, am_mul Q e o r h k →
    BOAgree Q e o (BUCoeff Q e o A B k) (BUCoeff Q e o E J g) ∧
    ∀ i F G, BORepeat Q e o (BUCoeff Q e o A B k) i F →
      BORepeat Q e o (BUCoeff Q e o E J g) i G →
      ∀ n x, BOTotal Q e o F n x ↔ BOTotal Q e o G n x) ∧
  (∀ i, (BUIndependent Q e o A B i ↔ BUIndependent Q e o E J i) ∧
    (BOFades Q e o (BUCoeff Q e o A B h) i ↔ BOFades Q e o (BUCoeff Q e o E J g) i)) ∧
  (BUClaim Q e o A B h ↔ BUClaim Q e o E J g)

theorem bxz_compare (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (ch : BXzScale Q e o A B E J r a b c d) (hr : rc_count Q e o r)
    (other : BUMask Q e o E J g) : BXzAgreement Q e o A B h E J g r := by
  obtain ⟨hh,⟨_,two,_,bh⟩,_⟩ := (bu_mask w hA hB).2 h mask
  obtain ⟨hE,hJ,_,_,g',_,_,_,read,_,_,pins⟩ := bxz_support w hA hB mask nh ch hr
  obtain ⟨hg,_,uniq⟩ := (bu_mask w hE hJ).2 g other
  have eq := uniq g' read
  have out := (bu_reading w hE hJ other).1
  have lift : ∀ k, am_mul Q e o r h k →
      BOAgree Q e o (BUCoeff Q e o A B k) (BUCoeff Q e o E J g) := by
    intro k rh
    have rk : CountDvd Q e o r k := ⟨h,hh,rh⟩
    refine be_finite_compare w hE hJ hg ?_ ?_
    · intro p hp
      constructor
      · intro pk
        exact cd_move w ((pins p hp).mpr (count_euclid w hp hr hh rh pk)) am_refl (am_rev eq)
      intro pg
      rcases (pins p hp).mp (cd_move w pg am_refl eq) with pr|ph
      · exact cd_trans w pr rk
      exact cd_trans w ph ⟨r,hr,aq_comm w rh (cd_axis w hh)⟩
    intro p x y hp keep
    exact bxz_grid w hA hB hE hJ ch hr hp (fun pr => keep (cd_trans w pr rk))
  obtain ⟨k,hk,rh⟩ := cd_mul w hr hh
  have same : ∀ i, BOFades Q e o (BUCoeff Q e o A B h) i ↔
      BOFades Q e o (BUCoeff Q e o E J g) i := fun i =>
    (be_finite w hA hB (be_one w hA hB) two hh bh hr ch.2.1 rh i).trans
      (be_finite_fades w (bu_data w (bu_law w hA hB hk)) out (lift k rh) i)
  refine ⟨fun _ _ _ => bxz_grid w hA hB hE hJ ch hr,?_,fun i => ⟨bxz_chain w ch,same i⟩,?_⟩
  · intro l rl
    refine ⟨lift l rl,?_⟩
    intro i F G first last
    have src := bu_data w (bu_law w hA hB (count_mul w hr hh rl))
    have rows := (bo_layers w src out first last am_refl).mpr (lift l rl)
    exact (biv_exact (A:=A) (B:=B) w (bo_layer w src first).2 (bo_layer w out last).2 rows).1
  exact ⟨fun claim i hi => (bxz_chain w ch).symm.trans ((claim i hi).trans (same i)),
    fun claim i hi => (bxz_chain w ch).trans ((claim i hi).trans (same i).symm)⟩

#print axioms BXzAgreement
#print axioms bxz_compare
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
