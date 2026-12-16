import ReturnUnitCentralLaw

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

/-- The homogeneity test on a single line is equivalent, under
    commutation and totality, to pulling back every probe. -/
theorem mg_central_homogeneous (s : Start Q e f o) (all : ∀ x, ∃ y, M x y)
    (c : mg_central Q e M) : mg_central_line Q e M ↔ ev_pull Q M := by
  refine ⟨?_,mg_central_line_of_pull s.1.spine⟩
  intro l
  obtain ⟨a,ea⟩ := all e
  exact mg_central_pull s all (mg_central_axis s.1.spine c (.inl rfl) ea)
    (fun m => mg_central_scale s all c l ea m)

/-- The centralizer among total homogeneous relations consists exactly
    of the scalar actions, up to equivalence of the output rows. -/
theorem mg_central_iff (s : Start Q e f o) (all : ∀ x, ∃ y, M x y) :
    mg_central Q e M ∧ mg_central_line Q e M ↔
    ∃ a, Radial Q e a ∧ ∀ {x y}, M x y → ProjectiveScale Q e a x y := by
  constructor
  · rintro ⟨c,l⟩
    obtain ⟨a,ea⟩ := all e
    exact ⟨a,mg_central_axis s.1.spine c (.inl rfl) ea,
      fun m => mg_central_scale s all c l ea m⟩
  rintro ⟨_,r,sc⟩
  exact ⟨mg_central_of_scale s.1.spine sc,
    mg_central_line_of_pull s.1.spine (mg_central_pull s all r sc)⟩

/-- The unit image is the unique scalar and the graph becomes the
    full scalar graph upon saturating the outputs by row equivalence. -/
theorem mg_central_graph (s : Start Q e f o) (all : ∀ x, ∃ y, M x y)
    (c : mg_central Q e M) (l : mg_central_line Q e M) (ea : M e a) :
    (∀ b, M e b → b=a) ∧ ∀ x y,
      (∃ z, M x z ∧ SameRow Q z y) ↔ ProjectiveScale Q e a x y := by
  have p := s.1.spine
  have sc {x y} (m : M x y) := mg_central_scale s all c l ea m
  refine ⟨fun _ m => p.axis (mg_central_axis p c (.inl rfl) ea)
    (pj_same p (sc m) (sc ea)),?_⟩
  intro x y
  constructor
  · rintro ⟨_,m,row⟩
    exact pj_row (sc m) row
  intro h
  obtain ⟨z,m⟩ := all x
  exact ⟨z,m,pj_same p (sc m) h⟩

theorem mg_central_one (Q : X → X → Prop) (e x : X) : ProjectiveScale Q e e x x :=
  ⟨.inl rfl,Eq,x,identity_dilation Q,rfl,rfl,fun _ => Iff.rfl⟩

/-- Squaring an arbitrary total homogeneous central relation is
    equivalent to squaring the single scalar read at the reference. -/
theorem mg_central_square (s : Start Q e f o) (all : ∀ x, ∃ y, M x y)
    (c : mg_central Q e M) (l : mg_central_line Q e M) (ea : M e a) :
    mg_central_involutive Q M ↔ Times Q e f a a e := by
  have p := s.1.spine
  have sc {x y} (m : M x y) := mg_central_scale s all c l ea m
  constructor
  · intro h
    obtain ⟨b,ab⟩ := all a
    have ae := mg_central_axis p c (.inl rfl) ea
    exact scaled_value p ae (pj_row (sc ab) (h ea ab))
  intro sq x y z m n
  exact pj_same p (pj_compose p (sc m) (sc n) sq) (mg_central_one Q e x)

/-- This equivalence leaves the square condition explicit. -/
theorem mg_central_classify (s : Start Q e f o) :
    ev_pull Q M ∧ mg_central Q e M ∧ mg_central_involutive Q M ↔
    (∀ x, ∃ y, M x y) ∧ ∃ a, Times Q e f a a e ∧
      ∀ {x y}, M x y → ProjectiveScale Q e a x y := by
  have p := s.1.spine
  constructor
  · rintro ⟨m,c,i⟩
    obtain ⟨a,ea⟩ := m.1 e
    have l : mg_central_line Q e M := mg_central_line_of_pull p m
    exact ⟨m.1,a,(mg_central_square s m.1 c l ea).mp i,
      fun h => mg_central_scale s m.1 c l ea h⟩
  rintro ⟨all,a,sq,sc⟩
  exact ⟨mg_central_pull s all (product_axes sq).1 sc,mg_central_of_scale p sc,
    fun h k => pj_same p (pj_compose p (sc h) (sc k) sq) (mg_central_one Q e _)⟩

#print axioms mg_central_homogeneous
#print axioms mg_central_iff
#print axioms mg_central_graph
#print axioms mg_central_one
#print axioms mg_central_square
#print axioms mg_central_classify
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
