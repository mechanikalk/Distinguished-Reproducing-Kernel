import BranchTracePair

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

/-- A product of supplied tables is live precisely when both
    factors are live. Transposition preserves both alternatives. -/
theorem branch_trace_named (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let flip := fun (A : X → X → Prop) i j => A j i
    ∀ U V, named U → named V →
      named (ReadThrough Q U V) ∧
      (SameViews Q (ReadThrough Q U V) ↔ SameViews Q U ∧ SameViews Q V) ∧
      named (flip U) ∧ (SameViews Q (flip U) ↔ SameViews Q U) := by
  intro blank named flip
  intro U V u v
  have live : SameViews Q (ReadThrough Q U V) ↔ SameViews Q U ∧ SameViews Q V := by
    refine ⟨?_,fun h => views_product w.1 h.1 h.2⟩
    intro r
    obtain ⟨j,h⟩ := (branch_identify w ee r).1
    obtain ⟨k,z,a,b,_⟩ := branch_product_contact w ee U V u v e j h
    exact ⟨u.resolve_right (fun no => no e k a),v.resolve_right (fun no => no z j b)⟩
  have rev : SameViews Q (flip U) ↔ SameViews Q U :=
    ⟨fun h => (branch_transport w ee (flip U) h).2.1,fun h => (branch_transport w ee U h).2.1⟩
  refine ⟨?_,live,?_,rev⟩
  · rcases v with s|no
    · rcases u with r|gone
      · exact .inl (views_product w.1 r s)
      refine .inr ?_
      intro i j h
      obtain ⟨k,_,p,_⟩ := branch_product_contact w ee U V (.inr gone) (.inl s) i j h
      exact gone i k p
    refine .inr ?_
    rintro i j ⟨x,_,h⟩
    exact no x j h
  rcases u with r|no
  · exact .inl (rev.mpr r)
  exact .inr (fun i j => no j i)

#print axioms branch_trace_named
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
