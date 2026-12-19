import BranchAlternatives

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

/-- Recover the compact incidence table as an actual table with the
    original views. Its action on all rows is the opposite operation. -/
theorem branch_compact (w : rw_marked Q e o f M D P)
    (row : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x) :
    SameViews Q (Links K) := by
  obtain ⟨n,V,en,_,_,v,ev⟩ := branch_other w (a:=e) am_one_left (am_one_live w)
  refine views_congr v ?_
  intro i j
  obtain ⟨u,iu⟩ := views_row (views_reverse v) i
  have nu : am_mul Q e o n i u := am_of (repeat_paired.mp (views_paired w.1 v)) ev iu
  exact (iu j).trans (((row i u).mp ((an_left w en).mp nu)) j).symm

/-- At the distinguished unit the two choices for the literal return
    test are exactly the incidence tables of the selected faces. Each
    acts as the identity when used on both sides of any same-view table. -/
theorem branch_unit (w : rw_marked Q e o f M D P) (ee : Q e e)
    (back : ∀ x y, Q x y ↔ Links L x y)
    (row : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x) :
    ∀ T,
      let face := (∀ i j, T i j ↔ Links K i j) ∨ (∀ i j, T i j ↔ Links L i j)
      (((SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
        ∀ S, SameViews Q S → ∀ t, Contact.A Q e t →
          (S e t ↔ ReadThrough Q T (ReadThrough Q S T) e t)) ↔ face) ∧
      (face → SameViews Q T ∧ ∀ S, SameViews Q S → ∀ i j,
        ReadThrough Q T (ReadThrough Q S T) i j ↔ S i j) := by
  have k := branch_compact w row
  have axis : Contact.A Q e e := .inl am_refl
  intro T face
  have act : face → SameViews Q T ∧ ∀ S, SameViews Q S → ∀ i j,
      ReadThrough Q T (ReadThrough Q S T) i j ↔ S i j := by
    rintro (h|h)
    · obtain ⟨n,en,ne⟩ := (an_group w).inverse e
      have r := views_congr k (S:=T) (fun i j => (h i j).symm)
      have et := fun t => (h e t).trans ((row e n).mp en t)
      exact ⟨r,fun _ s _ _ => branch_twice w r et ((an_left w en).mpr ne) s am_one_left _⟩
    have eq := fun i j => (h i j).trans (back i j).symm
    have r := views_congr (views_self Q) (S:=T) (fun i j => (eq i j).symm)
    exact ⟨r,fun _ s _ _ => branch_twice w r (eq e) am_one_left s am_one_left _⟩
  refine ⟨⟨?_,fun h => ⟨.inl (act h).1,fun _ s _ _ => ((act h).2 _ s _ _).symm⟩⟩,act⟩
  rintro ⟨allowed,ret⟩
  have r := allowed.resolve_right (fun empty => ((branch_empty w axis empty).mp ret) e ee)
  obtain ⟨a,ea,_⟩ := branch_scale w r
  have aa := (branch_square w axis r ea).mp ret
  rcases rr_square_split w (t:=e) am_one_left aa with same|opposite
  · have eq := (branch_same_scale w r (views_self Q) ea (fun _ => Iff.rfl)).mpr (am_rev same)
    exact .inr (fun i j => (eq i j).trans (back i j))
  exact .inl ((branch_same_scale w r k ea ((row e a).mp opposite)).mpr am_refl)

#print axioms branch_compact
#print axioms branch_unit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
