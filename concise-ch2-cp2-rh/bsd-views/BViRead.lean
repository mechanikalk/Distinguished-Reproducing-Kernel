import BWnReturn
import RRView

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

/-- Test the actual total at the row reproduced by T. For the bound,
    use the row reproduced by reading that same T through itself.
    The other view reads the signed total at the requested magnification. -/
def BViRead (Q : X → X → Prop) (e o : X) (G : X → X → Prop) : Prop :=
  ∀ m, rc_count Q e o m → ¬ SameRow Q m o →
    ∃ b, rc_count Q e o b ∧
      ∀ r T U n z v y, rc_count Q e o r → ¬ SameRow Q r o → Within Q e o b r →
        SameViews Q T → (∀ a, T e a ↔ Q r a) →
        SameViews Q U → (∀ a, U e a ↔ Q m a) →
        RRReads Q e n T → RRReads Q e z (ReadThrough Q T T) →
        BOTotal Q e o G n v → (∀ a, U v a ↔ Q y a) → Box Q e o y z

/-- A positive count specifies one whole view by its first image.
    Both the construction and comparison use the original relation. -/
theorem bvi_view (w : rw_marked Q e o f M D P) (sol : rax_solution Q e K L) (ee : Q e e)
    (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o) :
    ∃ T, SameViews Q T ∧ (∀ a, T e a ↔ Q r a) ∧
      ∀ U, SameViews Q U → (∀ a, U e a ↔ Q r a) → ∀ x y, T x y ↔ U x y := by
  obtain ⟨⟨_,bare,ret⟩,_⟩ := polar_local (polar_recover sol ee)
  rcases am_one_right w (cd_axis w hr) with ⟨_,ro⟩|⟨H,G,p,er,_⟩
  · exact (nr ro).elim
  obtain ⟨T,t,row,_⟩ := views_table (bare_symmetric bare) (repeat_paired.mpr (am_exact w p))
  have first := row e r er
  exact ⟨T,t,first,fun _ u other => pencil_pin bare ret ee t u
    (fun a => (first a).trans (other a).symm)⟩

/-- The same pinned view acts on every row, including a blank or
    negative signed total. No new action can be chosen for that total. -/
theorem bvi_action (w : rw_marked Q e o f M D P) (sol : rax_solution Q e K L) (ee : Q e e)
    (t : SameViews Q T) (first : ∀ a, T e a ↔ Q r a) :
    (∀ a, T x a ↔ Q y a) ↔ am_mul Q e o r x y := by
  have sym := bare_symmetric (polar_recover sol ee).2.1
  have pair := repeat_paired.mp (views_paired sym t)
  refine ⟨fun row => am_of pair first row,?_⟩
  intro rx
  obtain ⟨z,xt⟩ := pair.1.1 x
  have rz : am_mul Q e o r x z := am_of pair first xt
  exact fun a => (xt a).trans (am_congr w rz rx am_refl am_refl a)

/-- Use the restricted columns of the second return at both stages.
    The second witness is the composition of the first with itself. -/
theorem bvi_twice (w : rw_marked Q e o f M D P) (sol : rax_solution Q e K L) (ee : Q e e)
    (t : SameViews Q T) (first : ∀ a, T e a ↔ Q r a) :
    (RRReads Q e n T ∧ RRReads Q e z (ReadThrough Q T T)) ↔
      (am_mul Q e o r r n ∧ am_mul Q e o n n z) := by
  have sym := bare_symmetric (polar_recover sol ee).2.1
  have step : RRReads Q e n T ↔ am_mul Q e o r r n := rr_sign_square w sol ee t first
  have next : am_mul Q e o r r n →
      (RRReads Q e z (ReadThrough Q T T) ↔ am_mul Q e o n n z) := by
    intro rr
    have image := (bvi_action w sol ee t first).mpr rr
    exact rr_sign_square w sol ee (views_product sym t t)
      (fun a => (views_through t first).trans (image a))
  exact ⟨fun pair => ⟨step.mp pair.1,(next (step.mp pair.1)).mp pair.2⟩,
    fun pair => ⟨step.mpr pair.1,(next pair.1).mpr pair.2⟩⟩

/-- The return test preserves the cutoff at every magnification. -/
theorem bvi_read (w : rw_marked Q e o f M D P) (sol : rax_solution Q e K L) (ee : Q e e) :
    BViRead Q e o G ↔ BWnSquare Q e o G := by
  constructor
  · intro test m hm nm
    obtain ⟨b,hb,late⟩ := test m hm nm
    obtain ⟨U,u,um,_⟩ := bvi_view w sol ee hm nm
    refine ⟨b,hb,?_⟩
    intro r n v y z hr nr br rr scan mv nn
    obtain ⟨T,t,tr,_⟩ := bvi_view w sol ee hr nr
    obtain ⟨read,bound⟩ := (bvi_twice w sol ee t tr).mpr ⟨rr,nn⟩
    exact late r T U n z v y hr nr br t tr u um read bound scan
      ((bvi_action w sol ee u um).mpr mv)
  intro test m hm nm
  obtain ⟨b,hb,late⟩ := test m hm nm
  refine ⟨b,hb,?_⟩
  intro r T U n z v y hr nr br t tr u um read bound scan image
  obtain ⟨rr,nn⟩ := (bvi_twice w sol ee t tr).mp ⟨read,bound⟩
  exact late r n v y z hr nr br rr scan ((bvi_action w sol ee u um).mp image) nn

#print axioms BViRead
#print axioms bvi_view
#print axioms bvi_action
#print axioms bvi_twice
#print axioms bvi_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
