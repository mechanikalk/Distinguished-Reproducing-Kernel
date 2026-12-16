import ResponseSymmetry

/-!
An involution can be chosen before testing any of the reconstructions.
Its action on the common response detects failure of completeness.
Its action on one reconstruction detects failure of that one script.
-/
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Concise.FieldModel.SymmetryReview
open ClaudeModel ClaudeModel.Fld
open NativeIncidenceDiagram
open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidenceDiagram.LocalBook.Profile.Continuity
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Fibres
open Probes (Entries)
open MotionTest RankTest SymmetryTest ReflectionTest OrbitTest ExtensionTest
open Projective (Mark)
open EdgeTest
open Driven Common


variable {X : Type} {K L : Table X} {D : X → X → Prop} {e f o : X}

theorem swap_on_restriction {p : Prop} (r : ReturnsAt K e f o)
    (cov : Covers D) (rig : RigidMap D) (doo : D o o) (dee : D e e) (bad : Breaks K D)
    (part : Agree L (Common.Restrict K o p)) :
    Sym L D ↔ ¬ p := by
  constructor
  · intro ok hit
    exact bad.excludes ((agree_sym ((Common.fixed_iff r part).mpr hit) D).mpr ok)
  · intro miss
    have small (x y z : X) (cell : L x y z) : x=o ∧ y=o ∧ z=e := by
      obtain ⟨k,a⟩ := (part x y z).mp cell
      obtain ⟨rfl,rfl⟩ := a.resolve_right miss
      exact ⟨rfl,rfl,ActionFrame.single r k (r.1.1 _)⟩
    exact (SymReturn.tiny_symmetry small cov rig doo dee).2

/-- One and the same involution tests all three statements.
The second equivalence uses an actual pair of disagreeing triples.
The third uses ordinary negation and is weaker constructively. -/
theorem one_swap (r : ReturnsAt K e f o) (h : Repeat.Reports K e o) :
    ∃ D : X → X → Prop, Covers D ∧ RigidMap D ∧ (∀ x y, D x y → D y x) ∧
      D o o ∧ D e e ∧ Breaks K D ∧
      (Sym (Common.Shared K e) D ↔ ¬ Complete K e) ∧
      (Breaks (Common.Shared K e) D ↔ Complete K e) ∧
      ((¬ Sym (Common.Shared K e) D) ↔ SameSym K (Common.Shared K e)) ∧
      (∀ U, Script (Links K) e U →
        (Sym (Redo K e U) D ↔ ¬ ∃ z, Intersects (Links K) e U z)) := by
  obtain ⟨D,c,m,i,z,u,b,t⟩ := discriminating_swap r h
  have detect := swap_on_restriction r c m z u b (Repeat.simultaneous r h)
  refine ⟨D,c,m,i,z,u,b,detect,t.trans (Repeat.fixed_hits r h),?_,
    fun U s => swap_on_restriction r c m z u b (Repeat.response r h s)⟩
  exact (not_congr detect).trans ((all_relations_iff r h).symm.trans all_iff)

#print axioms swap_on_restriction
#print axioms one_swap
end Concise.FieldModel.SymmetryReview
