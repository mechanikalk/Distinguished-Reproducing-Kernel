import ReturnSymOrient
import ReturnSymTable


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}

variable {S T : X → Prop}

/-- Every solution of a single extension problem contains every
    admissible phase, in one order or the other. -/
theorem sy_successor (r : ReturnsAt K e f o)
    (sa : cl_emits K S a) (st : cl_emits K S t) (at' : Links K a t)
    (ext : cl_larger K S T) :
    ∃ x y i j, T x ∧ T y ∧ (∀ z, Growth.Step K S z → ¬ SameRow (Links K) x z) ∧
      K x y i ∧ K y x j ∧ i≠j ∧ Links K i j ∧
      ∀ u v, Cycle.OrthogonalOutputs K u v →
        T u ∧ ((K x y u ∧ K y x v) ∨ (K x y v ∧ K y x u)) := by
  obtain ⟨x,y,i,j,tx,ty,ti,tj,_,fresh,xy,yx,ij,ne,adj,_,_,_,_,only⟩ :=
    sy_force r sa st at' ext
  refine ⟨x,y,i,j,tx,ty,fresh,xy,yx,ne,ij,?_⟩
  intro u v hit
  have uv := (Cycle.output_iff r).mp hit
  rcases (only u).mp ⟨v,hit⟩ with eq|eq
  · subst u
    obtain rfl := adjoint_unique r.spine uv.1 adj
    exact ⟨ti,.inl ⟨xy,yx⟩⟩
  subst u
  obtain rfl := adjoint_unique r.spine uv.1 (adj.reverse r.spine)
  exact ⟨tj,.inr ⟨xy,yx⟩⟩

/-- The initial pair can be kept through any finite number of
    steps. Every valid history from this pair reproduces the two
    orientations on a row outside all previous points and outputs. -/
theorem sy_history (r : ReturnsAt K e f o) (nh : ¬ Origin (Links K) h) (test : sy_table K) :
    ∃ b, let S := fun z => z=h ∨ z=b
      ¬ SameRow (Links K) b h ∧
      (∀ x y d, S x → S y → K x y d → K y x d) ∧
      (∀ n : Nat, ∃ A : Nat → X → Prop, A 0 = S ∧
        ∀ k, k<n → cl_larger K (A k) (A (k+1))) ∧
      ∀ (A : Nat → X → Prop) (n : Nat), A 0 = S →
        (∀ k, k<n → cl_larger K (A k) (A (k+1))) →
        ∀ k, k<n → ∃ x y i j, A (k+1) x ∧ A (k+1) y ∧
          (∀ z, Growth.Step K (A k) z → ¬ SameRow (Links K) x z) ∧
          K x y i ∧ K y x j ∧ i≠j ∧ Links K i j ∧
          ∀ u v, Cycle.OrthogonalOutputs K u v →
            A (k+1) u ∧ ((K x y u ∧ K y x v) ∨ (K x y v ∧ K y x u)) := by
  obtain ⟨b,a,t,fresh,bh,hb,hh,at'⟩ := sy_seed r nh
  refine ⟨b,fresh,?_,fun n => cl_history_at r ((sy_table_iff r).mp test) n
    (Release.insert b (Release.single h)) ⟨h,.inl rfl⟩,?_⟩
  · rintro _ _ d (rfl|rfl) (rfl|rfl) cell
    · exact cell
    · exact datum_functional r.datum _ _ _ _ hb cell ▸ bh
    · exact datum_functional r.datum _ _ _ _ bh cell ▸ hb
    exact cell
  intro A n first grow k lt
  have old : A k h ∧ A k b := by
    induction k with
    | zero => exact first.symm ▸ (show (fun z => z=h ∨ z=b) h ∧ (fun z => z=h ∨ z=b) b from ⟨.inl rfl,.inr rfl⟩)
    | succ l ih =>
      have prev := Nat.lt_of_succ_lt lt
      have keep := (grow l prev).2.1
      exact ⟨keep _ (.inl (ih prev).1),keep _ (.inl (ih prev).2)⟩
  exact sy_successor r ⟨b,h,old.2,old.1,bh⟩ ⟨h,h,old.1,old.1,hh⟩ at' (grow k lt)

#print axioms sy_successor
#print axioms sy_history
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
