import ReturnMotionLab

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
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
variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}

/-- A live binary column, with a witness for each answer. -/
def pmr_binary (Q : X → X → Prop) (k : X) :=
  (∀ t, Radial Q k t → SameRow Q k t) ∧
  (∃ a b, Q a k ∧ ¬ Q b k) ∧ ∀ z, Q z k ∨ ¬ Q z k

theorem pmr_same (sym : ∀ x y, Q x y → Q y x) (r : pmr_binary Q k) :
    Same Q k x y ↔ (Q x k ↔ Q y k) := by
  refine ⟨fun h => h _ (.inl rfl),?_⟩
  intro h t rt
  have lift (a) : Q a k ↔ Q a t := ⟨fun u => sym _ _ ((r.1 _ rt a).mp (sym _ _ u)),
    fun u => sym _ _ ((r.1 _ rt a).mpr (sym _ _ u))⟩
  exact (lift _).symm.trans (h.trans (lift _))

theorem pmr_bridge (r : pmr_binary Q e)
    (d : Bridge Q Q D) (ke : D k e) : pmr_binary Q k := by
  obtain ⟨a,b,ae,be⟩ := r.2.1
  obtain ⟨x,xa⟩ := d.right a
  obtain ⟨y,yb⟩ := d.right b
  refine ⟨?_,⟨x,y,(d.edge xa ke).mpr ae,fun h => be ((d.edge yb ke).mp h)⟩,?_⟩
  · intro t rt
    obtain ⟨u,tu,_,ru⟩ := d.ray ke rt
    exact (ir_push_row d ke tu).mpr (r.1 u ru)
  intro z
  obtain ⟨w,zw⟩ := d.left z
  exact (r.2.2 w).imp (d.edge zw ke).mpr (fun h t => h ((d.edge zw ke).mp t))

theorem pmr_parallel (sym : ∀ x y, Q x y → Q y x) (bin : ∀ z, pmr_binary Q z)
    (m : pmx_map Q M) : Generation.Parallel Q M := by
  refine ⟨m.1,m.2.1,?_⟩
  intro k x y u v nk xu yv
  have r := bin k
  refine ⟨m.2.2 nk xu yv,?_⟩
  intro uv
  have one {a b c d} (ac : M a c) (bd : M b d)
      (cd : Same Q k c d) (ak : Q a k) : Q b k := by
    refine (r.2.2 b).resolve_right ?_
    intro bk
    have all (z) : Q z k ↔ Q d k := by
      obtain ⟨t,tz⟩ := m.2.1 z
      rcases r.2.2 t with hit|off
      · have tc := m.2.2 nk tz ac ((pmr_same sym r).mpr ⟨fun _ => ak,fun _ => hit⟩)
        exact ((pmr_same sym r).mp tc).trans ((pmr_same sym r).mp cd)
      exact (pmr_same sym r).mp (m.2.2 nk tz bd ((pmr_same sym r).mpr
        ⟨fun h => (off h).elim,fun h => (bk h).elim⟩))
    exact bk ((all b).mpr ((all a).mp ak))
  exact (pmr_same sym r).mpr ⟨one xu yv uv,one yv xu (fun z r => (uv z r).symm)⟩

theorem pmr_carry (sym : ∀ x y, Q x y → Q y x) (r : pmr_binary Q k)
    (m : Generation.Parallel Q M) (ab : M a b) (same : Q a k ↔ Q b k)
    (xy : M x y) : Q x k ↔ Q y k := by
  obtain ⟨s,_,sk,_⟩ := r.2.1
  have eq := (m.compare (fun z => z s (sym _ _ sk)) ab xy)
  have straight := (pmr_same sym r).symm.trans (eq.trans (pmr_same sym r))
  rcases r.2.2 a with t|t
  · exact ⟨fun h => (straight.mp ⟨fun _ => h,fun _ => t⟩).mp (same.mp t),
      fun h => (straight.mpr ⟨fun _ => h,fun _ => same.mp t⟩).mp t⟩
  exact ⟨fun h => (r.2.2 y).resolve_right fun no =>
    t ((straight.mpr ⟨fun u => (t (same.mpr u)).elim,fun u => (no u).elim⟩).mpr h),
    fun h => (r.2.2 x).resolve_right fun no =>
    t (same.mpr ((straight.mp ⟨fun u => (t u).elim,fun u => (no u).elim⟩).mpr h))⟩
#print axioms pmr_binary
#print axioms pmr_same
#print axioms pmr_bridge
#print axioms pmr_parallel
#print axioms pmr_carry
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
