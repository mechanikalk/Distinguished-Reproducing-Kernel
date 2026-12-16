import ReturnKeepSecond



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


variable {L A B : X → X → X → Prop}


/-- The existence of a trial pins the empty row. Matching the links
    of its reply with Q implies symmetry of Q and identifies the
    seed links without assuming the retention of any old answer. -/
theorem kp_edges_back (r : FullReply (kp_seed Q e o) L) (eq : Equivalent Q (Links L)) :
    Equivalent Q (Links (kp_seed Q e o)) := by
  obtain ⟨a,f,c,w,_,_⟩ := r
  obtain ⟨rfl,rfl⟩ := kp_mark w
  have left (x y : X) (q : Q x y) : Links (kp_seed Q a c) x y :=
    .inl ⟨c,a,.inl ⟨q,rfl⟩,fun _ => .inr ⟨rfl,rfl⟩⟩
  have no (x : X) (h : Q x c) := w.2.1 x (links_swap (left _ _ h))
  have ne : a≠c := by
    intro h
    subst a
    exact w.2.1 c (.inl ⟨c,c,.inr ⟨rfl,rfl⟩,fun _ => .inr ⟨rfl,rfl⟩⟩)
  have direct (x y : X) : KernelEdges (kp_seed Q a c) x y → Q x y := by
    rintro ⟨z,t,h,row⟩
    have zo := ((row c).resolve_left (fun h => no z h.1)).1
    exact (h.resolve_right (fun k => ne (k.2.symm.trans zo))).1
  exact fun x y => ⟨left x y,fun h => h.elim (direct _ _) (fun k =>
    (eq x y).mpr (links_swap ((eq y x).mp (direct y x k))))⟩

/-- With any constant row in the reply, every single seed label
    survives. The promise of a second reply supplies such a row. -/
theorem kp_automatic (r : FullReply (kp_seed Q e o) L) (eq : Equivalent Q (Links L))
    (row : ConstantRow L c a) : kp_answer Q e o L := by
  have v := kp_edges_back r eq
  have l : Equivalent (Links (kp_seed Q e o)) (Links L) :=
    fun x y => (v x y).symm.trans (eq x y)
  refine ⟨r,?_,fun x y => (eq x y).mpr⟩
  obtain ⟨u,f,t,w,_,rfl⟩ := r
  have g := kp_free_expand w l row
  obtain ⟨rfl,rfl⟩ := kp_mark w
  rintro x y z (⟨edge,rfl⟩|⟨rfl,rfl⟩)
  · exact (g.zero_label x y).mp ((v x y).mp edge)
  exact g.unit y

theorem kp_back (r : FullReply (kp_seed Q e o) L) (s : FullReply L A)
    (v : Equivalent Q (Links L)) : kp_answer Q e o L := by
  obtain ⟨_,_,_,w,_,_⟩ := s
  exact kp_automatic r v w.1

/-- Neither inclusion of tables, a unit reading, nor agreement between
    successive replies occurs in this criterion. -/
theorem kp_repeat : dg_base Q e o ↔
    ∃ L A, FullReply (kp_seed Q e o) L ∧ FullReply L A ∧
      Equivalent Q (Links L) ∧ Equivalent Q (Links A) := by
  constructor
  · intro base
    obtain ⟨L,A,h,s,v⟩ := kp_twice.mp base
    exact ⟨L,A,h.1,s,kp_seen h,v⟩
  rintro ⟨L,A,r,s,u,v⟩
  exact kp_again (kp_back r s u) s v

#print axioms kp_edges_back
#print axioms kp_automatic
#print axioms kp_back
#print axioms kp_repeat
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
