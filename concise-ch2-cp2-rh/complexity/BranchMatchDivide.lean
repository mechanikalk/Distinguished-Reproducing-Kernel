import BranchMatchHalf

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q M D P R S T : X → X → Prop}
variable {K L : X → X → X → Prop} {e o f a b c d n t u v x y z : X}

variable {A B U V W : X → X → Prop} {i j k m : X}
variable {F G H : (X → X → Prop) → Prop} {l p q h : X}
variable {Y Z C E : X → X → Prop}

/-- Each positive depth has two disjoint halves over the
    two roots of the given base. Their common size doubles to the full size. -/
theorem branch_match_divide (w : rw_marked Q e o f M D P) (ee : Q e e)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e)
    (turn : ∃ I, SameViews Q I ∧ ∀ i j, ReadThrough Q I I i j ↔ Links K i j) :
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ¬ SameRow Q n o → ∀ R, SameViews Q R → ∃ b j S T,
        rpow_at Q e o t j b ∧ IntrinsicSum Q b b d ∧ SameViews Q S ∧ SameViews Q T ∧
        ∀ A, (level d R A ↔ level b S A ∨ level b T A) ∧ ¬ (level b S A ∧ level b T A) := by
  intro move stage level
  intro t n d two power live R r
  have half : ¬ SameRow Q n o → ∃ b j, rpow_at Q e o t j b ∧ IntrinsicSum Q b b d := by
    refine rpow_induct power (fun h m => ¬ SameRow Q h o →
      ∃ b j, rpow_at Q e o t j b ∧ IntrinsicSum Q b b m) ?_ ?_
    · intro h m ho _ nz
      exact (nz ho).elim
    intro j _ b _ size _ _ prod _
    exact ⟨b,j,size,ad_right w (an_group w) two am_one_left am_one_left prod⟩
  obtain ⟨b,j,size,twice⟩ := half live
  obtain ⟨lift,up,_⟩ := branch_orientation w ee face turn
  have s := up R r
  let T := ReadThrough Q (lift R) (Links K)
  obtain ⟨other,diff⟩ := branch_exchange w ee face sq miss _ s.1
  have link (x y : X) : ReadThrough Q T T x y ↔ R x y := (other.2 x y).trans (s.2 x y)
  have split := branch_two_halves w ee b d (branch_power_cancel w two size).1
    twice R (lift R) T r s ⟨other.1,link⟩ diff
  exact ⟨b,j,lift R,T,size,twice,s.1,other.1,
    fun A => ⟨(split A).1,fun both => (split A).2 both.1 both.2⟩⟩

#print axioms branch_match_divide
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
