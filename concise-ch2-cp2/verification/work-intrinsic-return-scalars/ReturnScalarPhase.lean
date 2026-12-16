import ReturnScalarBase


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

/-- A skew-adjoint unit comes from the simultaneous law. -/
theorem cx_phase (h : rf_law Q e o) (s : Start Q e f o) :
    ∃ i, AxialPhase Q e f o i := by
  have p := s.1.spine
  have ab : Abelian Q e f := (commute_abelian p).mp s.2.1
  obtain ⟨n,neg⟩ := (Seed.moves p.incidence p.moves).solve p.origin
    (show Radial Q e e from .inl rfl) (zero_axis p.origin)
  obtain ⟨i,sq⟩ := (ev_square_iff p ab).mp (rf_forward h).2 n
    ((p.incidence.projective_plus p.moves _ _ _).mpr neg).2.1
  exact ⟨i,sy_skew p ab neg sq⟩

theorem cx_ab (s : Start Q e f o) : Abelian Q e f :=
  (commute_abelian s.1.spine).mp s.2.1

theorem cx_live (p : Spine Q e f o) (phase : AxialPhase Q e f o i) :
    Radial Q e i ∧ ¬ Origin Q i := by
  obtain ⟨j,h,u,_⟩ := phase
  exact ⟨h.radial,(live_factors p ((p.incidence.projective_times p.moves _ _ _).mpr u) p.unit).1⟩

theorem cx_unique (p : Spine Q e f o) (ab : Abelian Q e f)
    (ph : AxialPhase Q e f o i) (g : Cartesian Q e f i x a b)
    (h : Cartesian Q e f i x c d) : a=c ∧ b=d := by
  have ni := (cx_live p ph).2
  obtain ⟨_,adj,_,sum⟩ := ph
  exact RankTest.unique_coordinates p ab adj sum ni g h

theorem cx_add (p : Spine Q e f o) (ab : Abelian Q e f)
    (ph : AxialPhase Q e f o i) (g : Cartesian Q e f i x a b)
    (h : Cartesian Q e f i y c d) (l : Cartesian Q e f i z u v) :
    Plus Q e f x y z ↔ CartesianSum Q e f a b c d u v := by
  constructor
  · intro t
    obtain ⟨_,_,s,r⟩ := (g.plus_iff p h).mp t
    obtain ⟨rfl,rfl⟩ := cx_unique p ab ph r l
    exact s
  exact fun s => (g.plus_iff p h).mpr ⟨u,v,s,l⟩

theorem cx_mul (p : Spine Q e f o) (ab : Abelian Q e f)
    (ph : AxialPhase Q e f o i) (g : Cartesian Q e f i x a b)
    (h : Cartesian Q e f i y c d) (l : Cartesian Q e f i z u v) :
    Times Q e f x y z ↔ CartesianProduct Q e f a b c d u v := by
  constructor
  · intro t
    obtain ⟨_,_,s,r⟩ := (g.times_iff p ab ph h).mp t
    obtain ⟨rfl,rfl⟩ := cx_unique p ab ph r l
    exact s
  exact fun s => (g.times_iff p ab ph h).mpr ⟨u,v,s,l⟩

/-- The real component reads the adjoint via x + y = a + a. -/
theorem cx_trace (p : Spine Q e f o) (ab : Abelian Q e f)
    (ph : AxialPhase Q e f o i) (g : Cartesian Q e f i x a b) :
    Adjoint Q e f x y ↔ ∃ z, Plus Q e f a a z ∧ Plus Q e f x y z := by
  obtain ⟨w,t,adj,xw,aa⟩ := g.trace p ab ph
  constructor
  · intro xy
    exact ⟨t,aa,adjoint_unique p adj xy ▸ xw⟩
  rintro ⟨z,h,k⟩
  have eq := p.incidence.single p.moves aa h
  subst z
  exact (Seed.moves p.incidence p.moves).cancel p.origin xw k ▸ adj

#print axioms cx_phase
#print axioms cx_ab
#print axioms cx_live
#print axioms cx_unique
#print axioms cx_add
#print axioms cx_mul
#print axioms cx_trace
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
