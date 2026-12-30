import BKrTogether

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

variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

theorem bkr_ordered (w : rw_marked Q e o f M D P) (across : BKrAcross Q e o)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (first : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (last : BORepeat Q e o (BUCoeff Q e o A B h) j H)
    (ij : Within Q e o i j) :
    ∃ s, rc_count Q e o s ∧ ¬ SameRow Q s o ∧
      ∀ t, rc_count Q e o t → ¬ SameRow Q t o → CountDvd Q e o s t →
        (SameRow Q i j ↔ BKrTogether Q e o G H t) := by
  have base := (bu_reading w hA hB mask).1
  have out := (bo_layer w base last).2
  have refl : BOAgree Q e o (BUCoeff Q e o A B h) (BUCoeff Q e o A B h) :=
    fun n _ _ hn nn => base.2.2 n n _ _ hn nn am_refl
  have yes : ∀ t, rc_count Q e o t → ¬ SameRow Q t o → SameRow Q i j → BKrTogether Q e o G H t :=
    fun _ ht nt same => bkr_identical w (bo_layer w base first).2 out
      ((bo_layers w base base first last same).mpr refl) ht nt
  obtain ⟨d,hd,id'⟩ := ij
  rcases rc_cases hd with zero|⟨a,ha,ad⟩
  · exact ⟨e,count_one w,am_one_live w,fun t ht nt _ =>
      ⟨yes t ht nt,fun _ => (rc_add_zero w zero).mp id'⟩⟩
  obtain ⟨F,walk⟩ := bo_supply (F := G) ha
  have path := bsp_join w first (bo_more walk ad) id'
  have eq := (bo_layers w base base path last am_refl).mpr refl
  obtain ⟨g,k,s,_,_,_,_,hs,ns,rule⟩ := across A B h hA hB mask nh i G first a F walk
  refine ⟨s,hs,ns,?_⟩
  intro t ht nt st
  exact ⟨yes t ht nt,fun both => (bkr_separate w (bo_layer w base path).2 out eq ht nt
    (rule t ht nt st).2 both).elim⟩

/-- A shared cancellation at square scale, even only arbitrarily
    late, identifies the depth among all actual layers. -/
def BKrIdentity (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →
    ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
    ∀ j H, BORepeat Q e o (BUCoeff Q e o A B h) j H →
    ∃ s, rc_count Q e o s ∧ ¬ SameRow Q s o ∧
      ∀ t, rc_count Q e o t → ¬ SameRow Q t o → CountDvd Q e o s t →
        (SameRow Q i j ↔ BKrTogether Q e o G H t)

theorem bkr_identity (w : rw_marked Q e o f M D P) (across : BKrAcross Q e o) :
    BKrIdentity Q e o := by
  intro A B h hA hB mask nh i G first j H last
  have base := (bu_reading w hA hB mask).1
  rcases rc_distance w (bo_layer w base first).1 (bo_layer w base last).1 with ⟨d,hd,ij|ji⟩
  · exact bkr_ordered w across hA hB mask nh first last ⟨d,hd,ij⟩
  obtain ⟨s,hs,ns,rule⟩ := bkr_ordered w across hA hB mask nh last first ⟨d,hd,ji⟩
  refine ⟨s,hs,ns,?_⟩
  intro t ht nt st
  have test := rule t ht nt st
  exact ⟨fun ij => bkr_swap (test.mp (am_rev ij)),fun both => am_rev (test.mpr (bkr_swap both))⟩

#print axioms bkr_ordered
#print axioms BKrIdentity
#print axioms bkr_identity
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
