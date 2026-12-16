import MovingReturn
import ResponseSymmetry

/-!
All clauses are checked on one and the same countable model. The
symmetries of both signed comparisons, every finite reconstruction,
and the whole system agree. A particular limiting reconstruction
still misses an endpoint and acquires a symmetry.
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

open Euclid

/-- An independent inventory of named relationships: incidence, unit,
arithmetic operations, both signed duals, both quadrances, spreads and
their domains. Equivalence with all structural relations is derived. -/
theorem signed_system {X : Type} {K : Table X} {e f o : X}
    (r : ReturnsAt K e f o) (h : Repeat.Reports K e o) (D : X → X → Prop) :
    Recover (System K e) D ↔ CoherentMove D (Links K) (Links K) e e K K := by
  have t : Reproduction.Paired.ProjectiveBalance.Relational.RealizesTable (Links K) e f o K := ⟨r.datum,datum_links r.datum⟩
  exact (system_recovery r h D).trans (coherent_iff t t).symm

/-- A gap witnessed by a specific script, rather than a negation of a
universal. At every finite cutoff that very script returns the table. -/
theorem missing_endpoint :
    let K := Entries (compactPoint (F:=Euclid.Complex))
    ∃ U, Script (Links K) pe U ∧ (∀ k, Mark (Links K) pe k → Exact K (PrefixRedo K pe U k)) ∧
      (¬ ∃ z, Intersects (Links K) pe U z) ∧
      ∃ D, Sym (Redo K pe U) D ∧ ¬ Sym K D := by
  intro K
  have r := (ReflectionExamples.model_frame Euclid.Complex).1
  have h := failed_repeat.1
  obtain ⟨_,_,_,_,⟨U,s,finite,small,_⟩,_⟩ := failed_edges
  have miss : ¬ ∃ z, Intersects (Links K) pe U z := by
    intro hit
    have kept : Redo K pe U po pe pe :=
      (Repeat.response r h s po pe pe).mpr ⟨r.1.1 pe,.inr hit⟩
    have eo : (pe : Pt Euclid.Complex) = po := ((small _ _ _).mp kept).2.1
    exact r.spine.unit (eo.symm ▸ r.spine.origin)
  exact ⟨U,s,fun k mk => exact_of_agree (finite k mk).1,miss,
    Repeat.extra r h (Repeat.response r h s) miss⟩

/-- Conditions expressed without any limit success or failure. -/
structure Recomputed {X : Type} (K : Table X) (e f o : X) : Prop where
  returns : ReturnsAt K e f o
  whole : WholeComparison K
  reports : Repeat.Reports K e o
  localEdges : LocalEdges K e f
  orbit : OrbitEquation K e f o
  total : ∀ x y, ∃ z, K x y z ∧ ∀ w, K x y w → w=z
  generated : ∀ x, Range.Generated K x
  uniqueDomain : Range.Unique K
  joint : Exact K (JointRead K e f o)
  incidence : Exact K (Dual (Links K) e true)
  first : ∀ U, Script (Links K) e U → ∀ k, Mark (Links K) e k → Exact K (PrefixRedo K e U k)
  allRelations : ∀ (I : Type) (P : (I → X) → Prop), Structural (System K e) P ↔ Structural (Sym K) P
  allSymmetries : ∀ D, Recover (System K e) D ↔ Sym K D
  bothSigns : ∀ D, Sym K D ↔ CoherentMove D (Links K) (Links K) e e K K
  motion : ∃ j : X → X, (∀ x, j (j x) = x) ∧ j e=e ∧ j f=f ∧ j o=o ∧
    Recover (System K e) (fun x y => j x = y) ∧
    ∃ x z, K x e z ∧ K (j x) e (j z) ∧ j z ≠ z ∧ ¬ K (j x) e z

theorem recomputed_example :
    Recomputed (Entries (compactPoint (F:=Euclid.Complex))) pe pf po := by
  have r := (ReflectionExamples.model_frame Euclid.Complex).1
  obtain ⟨h,l,g,finites,_⟩ := failed_repeat
  obtain ⟨whole,unique,gen,_⟩ := radial_unique
  obtain ⟨inv,je,jf,jo,_,act,_⟩ := moving_return
  refine ⟨r,whole,h,l,g,?_,gen,unique,(joint_exact r).1,exact_of_agree (Repeat.signed r).1,
    fun U s k m => exact_of_agree (finites U s k m),system_relations r h,system_recovery r h,
    fun D => (system_recovery r h D).symm.trans (signed_system r h D),
    mirror,inv,je,jf,jo,(system_recovery r h _).mpr (acts inv act),moved_output⟩
  intro x y
  obtain ⟨z,_,entry,only⟩ := ActionFrame.value r x y
  exact ⟨z,entry,only⟩

theorem separation :
    let K := Entries (compactPoint (F:=Euclid.Complex))
    let P := Links K
    let S := Common.Shared K pe
    Recomputed K pe pf po ∧ Partners K (Dual Q pe false) pe pf po ∧
    Gap K pe ∧ ¬ Complete K pe ∧
    (∀ x y z, S x y z ↔ x=po ∧ y=po ∧ z=pe) ∧
    (∃ D, Sym S D ∧ ¬ Sym K D) ∧ ¬ SameRelations K S ∧
    (∀ i, ¬ Pressure P pe pf i) ∧
    ∃ i, LeanPencils P pe pf ∧ ¬ Box P ∧
      PencilMoves P pe pf ∧ Reflection P pe pf i ∧ Projection P pe pf ∧ ¬ PointTests P pe pf i := by
  intro K P S
  obtain ⟨U,s,_,miss,_⟩ := missing_endpoint
  obtain ⟨h,_,_,_,tiny,_,_,_,extra,_⟩ := failed_repeat
  obtain ⟨_,dual,rest⟩ := countable_geometry
  have bad : ¬ Complete K pe := fun c => miss (c U s)
  exact ⟨recomputed_example,dual,⟨U,s,miss⟩,bad,tiny,extra,
    fun a => (all_relations_iff recomputed_example.returns h).mp a bad,rest⟩

theorem not_forced :
    ¬ (∀ (X : Type) (K : Table X) (e f o : X), Recomputed K e f o → Complete K e) := by
  intro all
  exact separation.2.2.2.1 (all _ _ _ _ _ recomputed_example)

#print axioms signed_system
#print axioms missing_endpoint
#print axioms recomputed_example
#print axioms separation
#print axioms not_forced
end Concise.FieldModel.SymmetryReview
