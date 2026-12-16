import ClosureLimits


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

/-- The next bound is forced by the current bound itself. -/
theorem cl_next (r : ReturnsAt K e f o) (top : cl_bound K S y) :
    cl_bound K (Growth.Step K S) z ↔ K y y z := by
  have step (v : X) (yy : K y y v) : cl_bound K (Growth.Step K S) v := by
    obtain ⟨m,sm,mm⟩ := top.1
    exact ⟨⟨y,.inr ⟨m,m,sm,sm,mm⟩,yy⟩,(Range.transport r yy).mpr top.2⟩
  refine ⟨?_,step z⟩
  intro high
  obtain ⟨v,yy⟩ := Escape.table_value r y y
  exact cl_unique r (step v yy) high ▸ yy

/-- A canonical sequence of finite states, using the existing one-step
    growth operation at every index. -/
def cl_stage (K : X → X → X → Prop) (S : X → Prop) (n : Nat) : X → Prop :=
  Nat.rec S (fun _ B => Growth.Step K B) n

theorem cl_stages (r : ReturnsAt K e f o) (fs : Batch S) (live : ∃ x, S x) (n : Nat) :
    Batch (cl_stage K S n) ∧ ∃ x, cl_stage K S n x := by
  induction n with
  | zero => exact ⟨fs,live⟩
  | succ n ih =>
    obtain ⟨f,x,h⟩ := ih
    exact ⟨Release.finite_next r f,x,.inl h⟩

/-- The index is arbitrary. Each bound is unique and new, is the
    response cutoff for the old state, and serves also as the common
    anchor of a finite extension representing all its ordered readings. -/
theorem cl_evolution (r : ReturnsAt K e f o) (full : cl_full K)
    (fs : Batch S) (live : ∃ x, S x) (n : Nat) :
    let A := cl_stage K S n
    ∃ y, cl_bound K A y ∧ (∀ u, cl_bound K A u → u=y) ∧
      (∀ x, A x → ¬ SameRow (Links K) y x) ∧
      (∀ x, A x → History.Visible K e f y x) ∧
      (∀ z, cl_bound K (cl_stage K S (n+1)) z ↔ K y y z) ∧
      ∃ T, cl_larger K A T ∧ cl_store K A T y := by
  intro A
  obtain ⟨fa,ha⟩ := cl_stages r fs live n
  obtain ⟨T,ft,sub,y,top,new,store⟩ := cl_extend r full fa ha
  obtain ⟨m,am,mm⟩ := top.1
  exact ⟨y,top,fun _ g => cl_unique r g top,new,(cl_visible r am mm).mp top,
    fun _ => cl_next r top,T,⟨ft,sub,y,top,new,store⟩,store⟩

/-- Arbitrarily long histories of the larger extensions, with every
    representative included in the next input. No sequence choice. -/
theorem cl_history_at (r : ReturnsAt K e f o) (full : cl_full K)
    (n : Nat) (fs : Batch S) (live : ∃ x, S x) :
    ∃ A : Nat → X → Prop, A 0 = S ∧ ∀ k, k<n → cl_larger K (A k) (A (k+1)) := by
  induction n generalizing S with
  | zero => exact ⟨fun _ => S,rfl,fun _ lt => (Nat.not_lt_zero _ lt).elim⟩
  | succ n ih =>
    obtain ⟨T,step⟩ := cl_extend r full fs live
    obtain ⟨x,sx⟩ := live
    obtain ⟨A,eq,rest⟩ := ih step.1 ⟨x,step.2.1 x (.inl sx)⟩
    refine ⟨fun m => Nat.casesOn m S A,rfl,?_⟩
    intro k lt
    cases k with
    | zero => exact (show cl_larger K S (A 0) from eq.symm ▸ step)
    | succ k => exact rest k (Nat.le_of_succ_le_succ lt)

theorem cl_includes {A : Nat → X → Prop} {n : Nat}
    (steps : ∀ k, k<n → cl_larger K (A k) (A (k+1))) {i j : Nat} (le : i≤j)
    (end' : j≤n) (sx : A i x) : A j x := by
  induction le with
  | refl => exact sx
  | step h ih => exact (steps _ end').2.1 x (.inl (ih (Nat.le_of_succ_le end')))

/-- Every later state retains the exact old cells under every full reply
    and contains a new row bounding the earlier state. -/
theorem cl_persist (r : ReturnsAt K e f o) {A : Nat → X → Prop} {n : Nat}
    (steps : ∀ k, k<n → cl_larger K (A k) (A (k+1))) {i j : Nat} (lt : i<j)
    (end' : j≤n) :
    (∀ x, A i x → A j x) ∧
    (∀ L, FullReply K L → ∀ x y z, A i x → A i y → A i z →
      (Growth.Seen L (A j) x y z ↔ Growth.Seen K (A i) x y z)) ∧
    ∃ y, A j y ∧ cl_bound K (A i) y ∧ (∀ x, A i x → ¬ SameRow (Links K) y x) ∧
      cl_store K (A i) (A (i+1)) y := by
  have sub (x : X) := cl_includes (x:=x) steps (Nat.le_of_lt lt) end'
  obtain ⟨_,inc,y,top,fresh,store⟩ := steps i (Nat.lt_of_lt_of_le lt end')
  obtain ⟨m,sm,mm⟩ := top.1
  have hy := inc y (.inr ⟨m,m,sm,sm,mm⟩)
  refine ⟨sub,?_,y,cl_includes steps lt end' hy,top,fresh,store⟩
  intro L reply x y z sx sy sz
  have eq := MatchesAll.same (datum_full r.datum) reply x y z
  exact ⟨fun a => ⟨sx,sy,sz,eq.mpr a.2.2.2⟩,
    fun a => ⟨sub x sx,sub y sy,sub z sz,eq.mp a.2.2.2⟩⟩

#print axioms cl_next
#print axioms cl_stage
#print axioms cl_stages
#print axioms cl_evolution
#print axioms cl_history_at
#print axioms cl_includes
#print axioms cl_persist
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
