import BranchMagnitudeProduct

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

/-- Test every positive-valued multiplicative reading. Invariance
    under transposition is equivalent to factoring through the magnitude.
    Fixing the positive inputs then forces the magnitude itself. -/
theorem branch_factor (w : rw_marked Q e o f M D P) (ee : Q e e)
    (supply : ∀ x, Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ i, Contact.A Q e i →
        (S x i ↔ ReadThrough Q T (ReadThrough Q S T) e i)) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let flip := fun (A : X → X → Prop) i j => A j i
    let diag := fun A => ReadThrough Q A (flip A)
    let pos := fun A => SameViews Q A ∧ ∃ z, A z z
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let respects := fun (F : (X → X → Prop) → X → X → Prop) =>
      (∀ R, SameViews Q R → pos (F R)) ∧
      (∀ R S, SameViews Q R → SameViews Q S → equal R S → equal (F R) (F S)) ∧
      ∀ R S, SameViews Q R → SameViews Q S →
        equal (ReadThrough Q (F R) (F S)) (F (ReadThrough Q R S))
    let magnitude := fun A i j => ∃ B, root A B ∧ diag B i j
    ∀ F, respects F →
      ((∀ R, SameViews Q R → equal (F R) (F (flip R))) ↔
        (∀ R, SameViews Q R → equal (F R) (F (magnitude R)))) ∧
      ((∀ R, SameViews Q R → equal (F R) (magnitude R)) ↔
        (∀ R, SameViews Q R → equal (F R) (F (flip R))) ∧
        (∀ R, pos R → equal (F R) R)) := by
  intro equal flip diag pos root respects magnitude F law
  obtain ⟨h,_,inv⟩ := branch_magnitude_product w ee supply
  have mag := branch_magnitude w ee supply
  have trans (R : X → X → Prop) (r : SameViews Q R) : SameViews Q (flip R) :=
    (branch_transport w ee R r).2.1
  have test : (∀ R, SameViews Q R → equal (F R) (F (flip R))) ↔
      (∀ R, SameViews Q R → equal (F R) (F (magnitude R))) := by
    constructor
    · intro sym R r
      obtain ⟨p,rt,_⟩ := mag R r
      have f := trans R r
      have u := law.1 R r
      have v := law.1 _ p.1
      have left := branch_product_congr (Q:=Q)
        (show equal (F R) (F R) from fun _ _ => Iff.rfl) (sym R r)
      have mix := law.2.2 R _ r f
      have prod := law.2.2 _ _ p.1 p.1
      have right := law.2.1 _ _ (views_product w.1 p.1 p.1) (views_product w.1 r f) rt.2
      exact branch_positive_cancel w ee u.1 v.1 u.2 v.2 (fun i j =>
        ((left i j).trans (mix i j)).trans ((prod i j).trans (right i j)).symm)
    intro factor R r
    have f := trans R r
    have same := law.2.1 _ _ (h.1 R r).1 (h.1 _ f).1 (inv R r)
    exact fun i j => (factor R r i j).trans ((same i j).trans (factor _ f i j).symm)
  refine ⟨test,?_,?_⟩
  · intro force
    refine ⟨?_,?_⟩
    · intro R r i j
      exact (force R r i j).trans ((inv R r i j).trans (force _ (trans R r) i j).symm)
    intro R r i j
    exact (force R r.1 i j).trans (((mag R r.1).2.2.2.2).mp r.2 i j)
  rintro ⟨sym,fix⟩ R r i j
  exact (test.mp sym R r i j).trans (fix _ (h.1 R r) i j)

#print axioms branch_factor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
