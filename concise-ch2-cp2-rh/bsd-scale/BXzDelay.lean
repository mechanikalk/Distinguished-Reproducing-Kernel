import BXzLate
import BXzCompare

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

/-- A whole prefix of the actual signed totals, with a single
    common magnification and every successor reading. -/
def BXzPrefix (Q : X → X → Prop) (e o A B h n p : X) : Prop :=
  ∀ m, rc_count Q e o m → ¬ SameRow Q m o → Within Q e o m n →
    (∀ x z y, BOTotal Q e o (BODiv Q e o (BUCoeff Q e o A B h)) m x →
      am_mul Q e o m m z → am_mul Q e o p x y → IntrinsicSum Q z m y ∧ ¬ Box Q e o y z) ∧
    ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G → ¬ SameRow Q i o →
      ∃ x z y, BOTotal Q e o G m x ∧ am_mul Q e o m m z ∧ am_mul Q e o p x y ∧
        Smaller Q e o z y ∧ ¬ Box Q e o y z

/-- Start with the given equation, then choose an arbitrary finite
    length. One presentation works for all the positive endpoints
    through that length and for all positive depths at once. -/
theorem bxz_delay (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (two : IntrinsicSum Q e e p) (hn : rc_count Q e o n) :
    ∃ r a b c d E J g, rc_count Q e o r ∧ BXzScale Q e o A B E J r a b c d ∧
      Whole Q e o E ∧ Whole Q e o J ∧ BUMask Q e o E J g ∧ ¬ SameRow Q g o ∧
      BXzAgreement Q e o A B h E J g r ∧ BXzPrefix Q e o E J g n p := by
  obtain ⟨r,hr,nr,cover⟩ := count_common_multiple w hn
  obtain ⟨a,b,c,d,E,J,ch⟩ := bxz_make w hr nr A B
  obtain ⟨hE,hJ,_,_,g,_,_,_,other,ng,rg,_⟩ := bxz_support w hA hB mask nh ch hr
  have law := bu_law w hE hJ ((bu_mask w hE hJ).2 g other).1
  refine ⟨r,a,b,c,d,E,J,g,hr,ch,hE,hJ,other,ng,bxz_compare w hA hB mask nh ch hr other,?_⟩
  intro m hm nm mn
  have cm : BACovers Q e o m g :=
    fun j hj nj jm => cd_trans w (cover j hj nj (within_trans w jm mn)) rg
  refine ⟨fun _ _ _ read sq => bxz_prefix w hE hJ other hm nm cm read sq two,?_⟩
  intro i G path ni
  have data := (bo_layer w (bu_data w law) path).2
  obtain ⟨x,read⟩ := (bo_sum_data w (bo_sum_data w data)).1 m hm nm
  obtain ⟨z,_,sq⟩ := cd_mul w hm hm
  obtain ⟨y,py,_⟩ := am_total w (cd_axis w (rc_succ (count_one w) two)) x
  exact ⟨x,z,y,read,sq,py,bxz_late w law cm hm nm path ni read sq two py⟩

#print axioms BXzPrefix
#print axioms bxz_delay
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
