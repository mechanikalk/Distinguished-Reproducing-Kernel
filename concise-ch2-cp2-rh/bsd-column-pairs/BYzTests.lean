import BYzPick
import BYzUniform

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

/-- A single prime through the endpoint, with no ratio requirement
    and avoiding any fixed finite exclusion. -/
def BYzOne (Q : X → X → Prop) (e o B h i : X) : Prop :=
  ∀ k, rc_count Q e o k → ¬ SameRow Q k o → ∀ t, rc_count Q e o t → ¬ SameRow Q t o →
    ∃ N, rc_count Q e o N ∧ ∀ n, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o N n →
      BMvPick Q e o o B h i t e k n

/-- A common cutoff before the prime, even if p varies with n. -/
def BYzAll (Q : X → X → Prop) (e o B h i : X) : Prop :=
  ∀ k, rc_count Q e o k → ¬ SameRow Q k o →
    ∃ N, rc_count Q e o N ∧ ∀ n, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o N n →
      ∀ p g H x, CountPrime Q e o p → ¬ CountDvd Q e o p h →
        am_mul Q e o p h g → BORepeat Q e o (BUCoeff Q e o o B g) i H →
        BOTotal Q e o H n x → BEBox Q e o k e n x

theorem byz_tests (w : rw_marked Q e o f M D P)
    (hB : Whole Q e o B) (mask : BUMask Q e o o B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o o B h) i G) :
    (BOFades Q e o (BUCoeff Q e o o B h) i ↔ BYzOne Q e o B h i) ∧
    (BOFades Q e o (BUCoeff Q e o o B h) i ↔ BYzAll Q e o B h i) := by
  have ho : Whole Q e o o := .inl (rc_null am_refl)
  have hi := (bo_layer w (bu_reading w ho hB mask).1 path).1
  have back : BYzOne Q e o B h i → BOFades Q e o (BUCoeff Q e o o B h) i :=
    fun pick => ⟨G,path,byz_pick w hB mask nh path pick⟩
  have all : BOFades Q e o (BUCoeff Q e o o B h) i → BYzAll Q e o B h i :=
    fun ⟨_,rep,thin⟩ => byz_uniform w hB mask rep thin
  have some : BYzAll Q e o B h i → BYzOne Q e o B h i := by
    intro each
    have orig : BMvAll Q e o o B h i := by
      intro k hk nk
      obtain ⟨b,hb,late⟩ := each k hk nk
      refine ⟨b,hb,?_⟩
      intro p g H n x hp keep ph right hn nn large
      obtain ⟨c,_,pb⟩ := cd_mul w hp.1 hb
      have bc := be_mono w hb (be_pos w hp.1 hp.2.1)
        (am_one_right w (cd_axis w hb)) (aq_comm w pb (cd_axis w hb))
      exact late n hn nn (within_trans w bc (large c pb)) p g H x hp keep ph right
    intro k hk nk t ht nt
    exact bmv_some w ho hB mask nh hi orig ht nt k hk nk e (count_one w)
  exact ⟨⟨fun f => some (all f),back⟩,⟨all,fun a => back (some a)⟩⟩

#print axioms BYzOne
#print axioms BYzAll
#print axioms byz_tests
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
