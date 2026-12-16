import ReturnGeneratedCoherence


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


variable {L : X → X → X → Prop}
variable {s n g : X}


variable {A B : X → X → X → X → Prop} {r q : X}

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}


open Concise.FieldModel
variable {G H : Type} [Base G] [Base H]
variable {P : G → X → Prop} {a₁ a₂ a₃ : G}
open Concise.FieldModel.Ordered

variable {α β γ : series.Limit}

theorem ge_read_zero (h : rf_law Q e o) (s : Start Q e f o) :
    ge_read Q e f o series.zero o := by
  obtain ⟨P,m⟩ := ge_stage h s 0
  rw [series.zero_at 0]
  exact (ge_at h s m).mpr (ge_zero m.1)

theorem ge_read_one (h : rf_law Q e o) (s : Start Q e f o) :
    ge_read Q e f o series.one e := by
  obtain ⟨P,m⟩ := ge_stage h s 0
  rw [series.one_at 0]
  exact (ge_at h s m).mpr (ge_one m.1)

theorem ge_read_pos (h : rf_law Q e o) (s : Start Q e f o)
    (i : ge_read Q e f o α x) : nonneg α ↔ SquareValue Q e f x := by
  obtain ⟨n,a,rfl⟩ := series.represent α
  obtain ⟨P,m⟩ := ge_stage h s n
  exact (sign_at n a).trans (ge_positive_iff s (ordering n) m ((ge_at h s m).mp i))

theorem ge_read_plus (h : rf_law Q e o) (s : Start Q e f o)
    (i : ge_read Q e f o α x) (j : ge_read Q e f o β y)
    (k : ge_read Q e f o (series.add α β) z) : Plus Q e f x y z := by
  obtain ⟨n,a,b,rfl,rfl⟩ := series.represent2 α β
  obtain ⟨P,m⟩ := ge_stage h s n
  rw [series.at_add] at k
  exact ge_plus m.1 ((ge_at h s m).mp i) ((ge_at h s m).mp j) ((ge_at h s m).mp k)

theorem ge_read_plus_iff (h : rf_law Q e o) (s : Start Q e f o)
    (i : ge_read Q e f o α x) (j : ge_read Q e f o β y)
    (k : ge_read Q e f o γ z) : Plus Q e f x y z ↔ series.add α β = γ := by
  refine ⟨fun v => ?_,fun eq => ge_read_plus h s i j (eq.symm ▸ k)⟩
  obtain ⟨w,l⟩ := ge_total h s (series.add α β)
  have p := s.1.spine
  have eq := p.incidence.single p.moves (ge_read_plus h s i j l) v
  exact ge_read_inj h s (eq ▸ l : ge_read Q e f o (series.add α β) z) k

theorem ge_read_times (h : rf_law Q e o) (s : Start Q e f o)
    (i : ge_read Q e f o α x) (j : ge_read Q e f o β y)
    (k : ge_read Q e f o (series.mul α β) z) : Times Q e f x y z := by
  obtain ⟨n,a,b,rfl,rfl⟩ := series.represent2 α β
  obtain ⟨P,m⟩ := ge_stage h s n
  rw [series.at_mul] at k
  exact ge_times m.1 ((ge_at h s m).mp i) ((ge_at h s m).mp j) ((ge_at h s m).mp k)

theorem ge_read_times_iff (h : rf_law Q e o) (s : Start Q e f o)
    (i : ge_read Q e f o α x) (j : ge_read Q e f o β y)
    (k : ge_read Q e f o γ z) : Times Q e f x y z ↔ series.mul α β = γ := by
  refine ⟨fun v => ?_,fun eq => ge_read_times h s i j (eq.symm ▸ k)⟩
  obtain ⟨w,l⟩ := ge_total h s (series.mul α β)
  have p := s.1.spine
  have eq := p.incidence.rays.single (ge_read_times h s i j l) v
  exact ge_read_inj h s (eq ▸ l : ge_read Q e f o (series.mul α β) z) k

#print axioms ge_read_zero
#print axioms ge_read_one
#print axioms ge_read_pos
#print axioms ge_read_plus
#print axioms ge_read_plus_iff
#print axioms ge_read_times
#print axioms ge_read_times_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
