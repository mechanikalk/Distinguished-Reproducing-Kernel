import BLfReturn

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

/-- On a covered prefix the positive part for a nonnegative row
    satisfies the exact multiplication rule for the same clearing. -/
theorem bmag_rule (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G)
    (pos : ∀ i a, rc_count Q e o i → ¬ SameRow Q i o → G i a → rc_count Q e o a)
    (hl : rc_count Q e o l) (cover : BACovers Q e o n l) :
    ∀ i y, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o i n →
      BNpPart Q e o G l i y → rc_count Q e o y ∧
        ∃ a, G i a ∧ ∀ b, am_mul Q e o l a b → am_mul Q e o i y b := by
  intro i y hi ni lim read
  obtain ⟨q,hq,iq⟩ := cover i hi ni lim
  obtain ⟨a,ia⟩ := data.1 i hi ni
  have ha := pos i a hi ni ia
  obtain ⟨z,_,qa⟩ := cd_mul w hq ha
  have zy := (bnp_part w data hl).2.2 i i z y hi ni am_refl
    (.inr ⟨q,a,hq,iq,ia,.inl ⟨ha,qa⟩⟩) read
  exact ⟨bnp_count w read,a,ia,fun _ la =>
    am_move w (bhc_assoc w iq qa la) am_refl zy am_refl⟩

/-- At unit weight the entry multiplied by its position is the
    common clearing, independently of the covered position. -/
theorem bmag_ones (w : rw_marked Q e o f M D P)
    (hl : rc_count Q e o l) (cover : BACovers Q e o n l) :
    ∀ i y, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o i n →
      BNpPart Q e o (BAOnes Q e) l i y → rc_count Q e o y ∧ am_mul Q e o i y l := by
  intro i y hi ni lim read
  obtain ⟨hy,a,ae,rule⟩ := bmag_rule w (ba_ones w)
    (fun _ _ _ _ ve => count_move w (count_one w) (am_rev ve)) hl cover i y hi ni lim read
  exact ⟨hy,rule l (am_move w (am_one_right w (cd_axis w hl)) am_refl (am_rev ae) am_refl)⟩

#print axioms bmag_rule
#print axioms bmag_ones
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
