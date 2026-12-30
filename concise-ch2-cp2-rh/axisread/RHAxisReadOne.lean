import RHAxisReadFaces


set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Normalize a presentation without selecting a unit. On a
    solution this preserves both output graphs at every valid mark. -/
theorem axisread_level (s : rax_solution Q e K L) :
    ContactLevel Q e e ∧ rax_solution (ContactLevel Q) e K L := by
  obtain ⟨o,f,M,D,P,w,left,right⟩ := au_criterion.mp (rax_solution_iff.mp s)
  obtain ⟨loop,side⟩ := bare_level w
  refine ⟨loop,rax_solution_iff.mpr (au_criterion.mpr ?_)⟩
  rcases side with d|d
  · exact au_transfer d ⟨o,f,M,D,P,w,left,right⟩
  exact au_transfer d (hs_flip_fixed w left right)

/-- Recognition of a single proposed graph by exact comparison.
    Neither a second table nor an initial frame has to be supplied. -/
theorem axisread_one :
    hs_face K ↔
    let T := ContactLevel (Links K)
    (∀ x k t, T k t ↔ ∃ o d z, Origin T o ∧
      PairLink T x k d o ∧ PairLink T d o x z ∧ T t z ∧
      (T z z → (Contact.A T z x → Origin T x ∨ ∃ H G i, Contact.Paired T H G ∧ H z i ∧ T i x) ∧
      ∃ u v, Contact.A T z u ∧ Contact.Match T u z z v ∧
        ∀ H G, Contact.Paired T H G → ∀ i j, H z i → G x j → Contact.Match T i j v u)) ∧
    ∃ i, T i i ∧ ((∀ x y a, K x y a ↔ PathCompact T i x y a) ∨
      (∀ x y b, K x y b ↔ PathPartner T i x y b)) := by
  constructor
  · intro face
    obtain ⟨e,s|s⟩ := hs_face_runs.mp face
    · obtain ⟨loop,sol⟩ := axisread_level s
      exact ⟨(axisread_criterion.mp ⟨e,_,_,loop,sol⟩).2,e,loop,
        .inl (incidence_equation sol).2.2.1⟩
    obtain ⟨loop,sol⟩ := axisread_level s
    exact ⟨(axisread_criterion.mp ⟨e,_,_,loop,sol⟩).2,e,loop,
      .inr (incidence_equation sol).2.2.2⟩
  rintro ⟨test,i,loop,eq⟩
  obtain ⟨_,_,_,sol⟩ := unitrow_criterion.mpr ⟨loop,axisread_extract test⟩
  obtain ⟨o,f,M,D,P,w,left,right⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  rcases eq with k|k
  · have back (x y a : X) := (k x y a).trans (incidence_compact w)
    exact (hs_face_of (rax_solution_iff.mpr (au_criterion.mpr
      ⟨o,f,M,D,P,w,back,right⟩))).1
  have back (x y a : X) := (k x y a).trans (incidence_partner w)
  exact (hs_face_of (rax_solution_iff.mpr (au_criterion.mpr
    ⟨o,f,M,D,P,w,left,back⟩))).2

#print axioms axisread_level
#print axioms axisread_one
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
