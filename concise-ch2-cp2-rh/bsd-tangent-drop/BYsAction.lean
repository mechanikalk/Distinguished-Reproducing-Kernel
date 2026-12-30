import BYrModel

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
variable {A B ρ : X} {C H' : X → Prop}

/-- Prescribe the chord through r and y. Match the ordinate at y on
    the other line, then use the opposite ordinate at r through z. -/
theorem bys_carry (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (line : BULine Q e o A B x y z)
    (left : BCuChord Q e o A B r ρ y v i j a c)
    (ny : ¬ SameRow Q r y) (nz : ¬ SameRow Q r z)
    (proper : ¬ SameRow Q y z ∨ ¬ SameRow Q x y) :
    ∃ k, BULine Q e o A B r z k ∧ BULine Q e o A B x i k := by
  obtain ⟨_,_,_,_,base⟩ := byr_first w left.2.1 (byr_swap w line)
  obtain ⟨σ,opp⟩ := (an_group w).reversible.onto ρ o
  obtain ⟨k,_,_,_,right⟩ := bcu_secant w hA hB (bcu_reverse w left.1 opp) base.2.2.1 nz
  exact ⟨k,(bcu_lines w right).1,
    byr_shift w hA hB (byr_exchange w base) left right opp nz proper (.inl ny)⟩

theorem bys_pass (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (line : BULine Q e o A B x y z) (left : BULine Q e o A B r y i)
    (ny : ¬ SameRow Q r y) (nz : ¬ SameRow Q r z)
    (proper : ¬ SameRow Q y z ∨ ¬ SameRow Q x y) :
    ∃ k, BULine Q e o A B r z k ∧ BULine Q e o A B x i k := by
  obtain ⟨_,_,_,_,_,chord⟩ := byr_chord w left
  exact bys_carry w hA hB line chord ny nz proper

/-- The inputs preserving H' on every line form a closed family.
    It therefore suffices to test the old inputs and r. -/
theorem bys_action (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (live : ∀ x, H' x → BULive Q e o A B x)
    (move : ∀ x y, H' x → SameRow Q x y → H' y)
    (old : ∀ x, C x → H' x) (pt : H' r)
    (step : ∀ x y z, (C x ∨ SameRow Q r x) → H' y → BULine Q e o A B x y z → H' z) :
    ∀ x, BUSpan Q e o A B C r x → H' x := by
  let acts := fun a => H' a ∧ ∀ v z, H' v → BULine Q e o A B a v z → H' z
  have closed : BUClosed Q e o A B acts := by
    refine ⟨fun a ha => live a ha.1,?_,?_⟩
    · intro a b ha ab
      exact ⟨move a b ha.1 ab,fun v z hv line =>
        ha.2 v z hv (byr_move w line (am_rev ab) am_refl am_refl)⟩
    intro a b c ha hb hit
    have hc := ha.2 b c hb.1 hit
    refine ⟨hc,?_⟩
    intro v z hv line
    rcases hs_row_cases w b c with bc|nbc
    · exact hb.2 v z hv (byr_move w line (am_rev bc) am_refl am_refl)
    rcases hs_row_cases w b v with bv|nbv
    · exact hb.2 c z hc (byr_move w (byr_swap w line) (am_rev bv) am_refl am_refl)
    rcases hs_row_cases w z c with zc|nzc
    · exact move c z hc (am_rev zc)
    obtain ⟨k,bvk,zak⟩ := bys_pass w hA hB (byr_swap w (byr_rotate w line))
      (byr_rotate w (byr_swap w hit)) nbc nbv (.inr nzc)
    exact ha.2 k z (hb.2 v k hv bvk) (byr_rotate w (byr_swap w zak))
  have incl : ∀ a, C a → acts a := fun a ca =>
    ⟨old a ca,fun v z => step a v z (.inl ca)⟩
  have seed : acts r := ⟨pt,fun v z => step r v z (.inr am_refl)⟩
  exact fun _ got => (got acts closed incl seed).1

/-- A line through the distinct third position of r,r reduces to
    two lines through r, apart from the displayed coincidences. -/
theorem bys_twice (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (pt : BUPoint Q e o A B r ρ) (line : BULine Q e o A B r r t)
    (ne : ¬ SameRow Q r t) (nx : ¬ SameRow Q r x)
    (given : BULine Q e o A B t x z) :
    SameRow Q x z ∨ SameRow Q r z ∨
      ∃ y, BULine Q e o A B r x y ∧ BULine Q e o A B r y z := by
  rcases hs_row_cases w x z with xz|diff
  · exact .inl xz
  have proper : ¬ SameRow Q t x ∨ ¬ SameRow Q z t := by
    rcases hs_row_cases w t x with tx|ntx
    · exact .inr (fun zt => diff (am_trans (am_rev tx) (am_rev zt)))
    exact .inl ntx
  obtain ⟨_,_,_,contact⟩ := byr_contact w pt line
  obtain ⟨y,rxy,zry⟩ := bys_carry w hA hB (byr_swap w (byr_rotate w given))
    (byr_turn w contact) ne nx proper
  exact .inr (.inr ⟨y,rxy,byr_rotate w (byr_swap w zry)⟩)

#print axioms bys_carry
#print axioms bys_pass
#print axioms bys_action
#print axioms bys_twice
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
