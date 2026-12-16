import StateDirectStore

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


/-- The common anchor is emitted by an old diagonal. Its own
    diagonal differs from that of every old point. -/
def se_anchor (K : X → X → X → Prop) (S : X → Prop) (y : X) :=
  (∃ m, S m ∧ K m m y) ∧ (¬ Origin (Links K) y) ∧
    (∀ t, S t → ¬ SameRow (Links K) y t) ∧
    ∃ z, K y y z ∧ ∀ t, S t → ¬ K t t z

theorem se_fresh (r : ReturnsAt K e f o) (fs : Batch S) (live : ∃ x, S x) :
    ∃ y, se_anchor K S y := by
  obtain ⟨_,_,m,y,z,sm,_,mm,_,yy,miss⟩ :=
    Release.finite_return r (show Agree K K from fun _ _ _ => Iff.rfl) fs live
  have cell := mm.2.2.2
  exact ⟨y,⟨m,sm,cell⟩,(Temperature.diagonal r cell).2.2,
    fun t st row => miss t st ((r.rows.2.2 row row z).mp yy),z,yy,miss⟩

def se_larger (K : X → X → X → Prop) (S T : X → Prop) :=
  Batch T ∧ (∀ x, Growth.Step K S x → T x) ∧
    ∃ y, se_anchor K S y ∧ se_store K S T y

theorem se_extend (r : ReturnsAt K e f o) (fs : Batch S) (live : ∃ x, S x) :
    ∃ T, se_larger K S T := by
  obtain ⟨y,a⟩ := se_fresh r fs live
  obtain ⟨m,sm,mm⟩ := a.1
  obtain ⟨T,ft,sub,store⟩ := se_build r fs (y:=y) (.inr ⟨m,m,sm,sm,mm⟩) a.2.1
  exact ⟨T,ft,sub,y,a,store⟩

/-- Each extension becomes the next input. An arbitrary finite
    horizon can be reached without a choice of an infinite path. -/
theorem se_history (r : ReturnsAt K e f o) (n : Nat) (fs : Batch S) (live : ∃ x, S x) :
    ∃ A : Nat → X → Prop, A 0 = S ∧ ∀ k, k<n → se_larger K (A k) (A (k+1)) := by
  induction n generalizing S with
  | zero => exact ⟨fun _ => S,rfl,fun _ lt => (Nat.not_lt_zero _ lt).elim⟩
  | succ n ih =>
    obtain ⟨T,step⟩ := se_extend r fs live
    obtain ⟨x,sx⟩ := live
    obtain ⟨A,eq,rest⟩ := ih step.1 ⟨x,step.2.1 x (.inl sx)⟩
    refine ⟨fun m => Nat.casesOn m S A,rfl,?_⟩
    intro k lt
    cases k with
    | zero => exact (show se_larger K S (A 0) from eq.symm ▸ step)
    | succ k => exact rest k (Nat.le_of_succ_le_succ lt)

theorem se_includes {A : Nat → X → Prop} {n : Nat}
    (steps : ∀ k, k<n → se_larger K (A k) (A (k+1))) {i j : Nat} (le : i≤j)
    (end' : j≤n) (sx : A i x) : A j x := by
  induction le with
  | refl => exact sx
  | step h ih => exact (steps _ end').2.1 x (.inl (ih (Nat.le_of_succ_le end')))

theorem se_persist (r : ReturnsAt K e f o) {A : Nat → X → Prop} {n : Nat}
    (steps : ∀ k, k<n → se_larger K (A k) (A (k+1))) {i j : Nat} (lt : i<j)
    (end' : j≤n) :
    (∀ x, A i x → A j x) ∧
    (∀ L, FullReply K L → ∀ x y z, A i x → A i y → A i z →
      (Growth.Seen L (A j) x y z ↔ Growth.Seen K (A i) x y z)) ∧
    ∃ y, A j y ∧ se_anchor K (A i) y ∧ se_store K (A i) (A (i+1)) y := by
  have sub (x : X) := se_includes (x:=x) steps (Nat.le_of_lt lt) end'
  obtain ⟨_,inc,y,anc,store⟩ := steps i (Nat.lt_of_lt_of_le lt end')
  obtain ⟨m,sm,mm⟩ := anc.1
  have hy := inc y (.inr ⟨m,m,sm,sm,mm⟩)
  refine ⟨sub,?_,y,se_includes steps lt end' hy,anc,store⟩
  intro L reply x y z sx sy sz
  have eq := MatchesAll.same (datum_full r.datum) reply x y z
  exact ⟨fun a => ⟨sx,sy,sz,eq.mpr a.2.2.2⟩,
    fun a => ⟨sub x sx,sub y sy,sub z sz,eq.mp a.2.2.2⟩⟩

#print axioms se_anchor
#print axioms se_fresh
#print axioms se_larger
#print axioms se_extend
#print axioms se_history
#print axioms se_includes
#print axioms se_persist
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
