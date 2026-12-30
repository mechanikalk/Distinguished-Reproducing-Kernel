import RHDeletion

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

variable {K L : X → X → X → Prop} {g h : X}

/-- An arbitrary table motion through the one observed input-output
    pair suffices. The central extension is forced as a relation
    on all points. No scalar form is imposed on the given motion. -/
theorem deletion_extension (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ra : Aligned Q e a) (live : ¬ SameRow Q a o) (bd : IntrinsicSum Q b d a)
    (pd : am_mul Q e o p d t) (ma : am_mul Q e o m a t) :
    ((∃ R, TableAction K R ∧ R a t) ∨ (∃ R, TableAction L R ∧ R a t)) ↔
    hs_central K (DeletionAction Q e o p a b) ∧ hs_central L (DeletionAction Q e o p a b) ∧
      ∀ R, (hs_central K R ∨ hs_central L R) → R a t →
        ∀ x y, R x y ↔ DeletionAction Q e o p a b x y := by
  have graph := deletion_graph w ra live bd pd ma
  have act := (graph a t).mpr ma
  obtain ⟨ke,le,ck,cl⟩ := deletion_return w k' l' ra live bd pd ma
  constructor
  · intro any
    have unit : NormAt Q e o m e := by
      rcases any with ⟨_,move,at'⟩|⟨_,move,at'⟩
      · obtain ⟨z,h,_⟩ := (ac_total w a a).1
        have entry := (k' _ _ _).mpr h
        exact ke.mp ⟨z,entry,(move.compares at' at' z).mp entry⟩
      obtain ⟨z,h,_⟩ := (ac_total w a a).2
      have entry := (l' _ _ _).mpr h
      exact le.mp ⟨z,entry,(move.compares at' at' z).mp entry⟩
    refine ⟨ck.mp unit,cl.mp unit,?_⟩
    intro R cent at' x y
    have sol := rax_solution_iff.mpr (au_criterion.mpr ⟨o,f,M,D,P,w,k',l'⟩)
    have first := cent.elim id (hs_central_both sol R).mpr
    obtain ⟨u,_,_,_,rel⟩ := (hs_center_iff w k' l' R).mp first
    have ua := (rel a t).mp at'
    exact (rel x y).trans (deletion_graph w ra live bd pd ua x y).symm
  exact fun h => .inl ⟨_,h.1.1,act⟩

#print axioms deletion_extension
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
