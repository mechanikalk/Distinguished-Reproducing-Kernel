import BranchSwitch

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

/-- An observation respecting table agreement has the same answer at
    the end of the decomposition as on the table itself. -/
theorem branch_leaf_test (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    ∀ R, SameViews Q R → ∀ P : (X → X → Prop) → Prop,
      (∀ A B, equal A B → (P A ↔ P B)) → (finds e R P ↔ P R) := by
  intro equal move stage level finds R r P ok
  have leaf := (branch_leaf w ee).1 R r
  constructor
  · rintro ⟨U,h,p⟩
    exact (ok R U ((leaf U).mp h)).mpr p
  exact fun p => ⟨R,(leaf R).mpr (fun _ _ => Iff.rfl),p⟩

/-- Choose the two first branches once. At every remaining depth
    their descendant sets are inhabited, disjoint and exhaustive.
    An arbitrary test of a leaf distributes over this actual split. -/
theorem branch_subtree (w : rw_marked Q e o f M D P) (ee : Q e e)
    (supply : ∀ x, Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ i, Contact.A Q e i →
        (S x i ↔ ReadThrough Q T (ReadThrough Q S T) e i)) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    ∀ R, SameViews Q R →
      ∃ S T, root R S ∧ root R T ∧ ¬ equal S T ∧
        (∀ A, root R A → equal S A ∨ equal T A) ∧
        ∀ t n d m, IntrinsicSum Q e e t → rpow_at Q e o t n d → IntrinsicSum Q d d m →
          (∃ U, level d S U) ∧ (∃ V, level d T V) ∧
          (∀ U, level m R U ↔ level d S U ∨ level d T U) ∧
          (∀ U V, level d S U → level d T V → ¬ equal U V) ∧
          ∀ P, finds m R P ↔ finds d S P ∨ finds d T P := by
  intro equal move stage level root finds R r
  obtain ⟨x,axis,live,_,test⟩ := branch_lift w ee r
  have alt := (branch_alternatives w ee x axis (supply x axis)).2
  obtain ⟨_,S,T,_,_,s,h,_,_,_,diff,all⟩ := alt.resolve_left (fun no => live no.1)
  have rs := (test S).mp s
  have rt := (test T).mp h
  have cases' (A : X → X → Prop) (a : root R A) : equal S A ∨ equal T A :=
    all A ((test A).mpr a)
  refine ⟨S,T,rs,rt,diff,cases',?_⟩
  intro t n d m two power dd
  have path {A : X → X → Prop} (a : SameViews Q A) : ∃ U, level d A U := by
    obtain ⟨y,ay,ly,ey,_⟩ := branch_lift w ee a
    obtain ⟨U,u⟩ := (branch_path w ee two supply).2 n d power y ay ly
    exact ⟨U,a,y,ey,u⟩
  have first := branch_front w ee (branch_power_cancel w two power).1 dd R r
  have split (U : X → X → Prop) : level m R U ↔ level d S U ∨ level d T U := by
    refine (first U).trans ?_
    constructor
    · rintro ⟨A,a,_,y,ey,out⟩
      rcases cases' A a with sa|ta
      · exact .inl ⟨rs.1,y,fun j => (sa e j).trans (ey j),out⟩
      exact .inr ⟨rt.1,y,fun j => (ta e j).trans (ey j),out⟩
    rintro (p|p)
    · exact ⟨S,rs,p⟩
    exact ⟨T,rt,p⟩
  refine ⟨path rs.1,path rt.1,split,?_,?_⟩
  · exact fun U V u v same => diff ((branch_leaf w ee).2 d S T U V u v same)
  intro P
  constructor
  · rintro ⟨U,u,p⟩
    rcases (split U).mp u with a|a
    · exact .inl ⟨U,a,p⟩
    exact .inr ⟨U,a,p⟩
  rintro (⟨U,u,p⟩|⟨U,u,p⟩)
  · exact ⟨U,(split U).mpr (.inl u),p⟩
  exact ⟨U,(split U).mpr (.inr u),p⟩

#print axioms branch_leaf_test
#print axioms branch_subtree
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
