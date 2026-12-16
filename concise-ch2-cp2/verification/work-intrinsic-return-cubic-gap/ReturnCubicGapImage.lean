import ReturnScalarRecord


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

/-- The compact table attains the internally doubled unit. -/
def cb_target (K : X → X → X → Prop) (e : X) : Prop :=
  ∃ x y d, Projective.plus (Links K) e e e d ∧ K x y d

/-- Two applications of the recovered product give the doubled unit. -/
def cb_cube (Q : X → X → Prop) (e f : X) : Prop :=
  ∃ x y d, Times Q e f x x y ∧ Times Q e f y x d ∧ Plus Q e f e e d

/-- The image of the entire compact table is already attained in the
    reference column. For the cube of x, use the entry at x − 1. -/
theorem cb_column (p : Spine Q e f o) (d : X) :
    (∃ x, Radial Q e x ∧ Dual Q e true x e d) ↔
      ∃ x y, Times Q e f x x y ∧ Times Q e f y x d := by
  have mul := p.incidence.projective_times p.moves
  constructor
  · rintro ⟨_,_,x,_,y,sq,cube⟩
    exact ⟨x,y,(mul _ _ _).mp sq,(mul _ _ _).mp cube⟩
  rintro ⟨x,y,sq,cube⟩
  obtain ⟨a,shift⟩ := (Seed.moves p.incidence p.moves).solve p.origin
    (show Radial Q e e from .inl rfl) (product_axes sq).1
  have add := (p.incidence.projective_plus p.moves _ _ _).mpr shift
  have ra := add.2.1
  exact ⟨a,ra,x,⟨a,line_pair p ra (adjoint_unit p) (p.unit_right ra),add⟩,
    y,(mul _ _ _).mpr sq,(mul _ _ _).mpr cube⟩

theorem cb_range (p : Spine Q e f o) (d : X) :
    (∃ x y, Dual Q e true x y d) ↔
      ∃ x y, Times Q e f x x y ∧ Times Q e f y x d := by
  constructor
  · rintro ⟨_,_,x,_,y,sq,cube⟩
    have mul := p.incidence.projective_times p.moves
    exact ⟨x,y,(mul _ _ _).mp sq,(mul _ _ _).mp cube⟩
  intro c
  obtain ⟨x,_,k⟩ := (cb_column p d).mpr c
  exact ⟨x,e,k⟩

/-- Incidence equivalence identifies the doubled unit without fixing any
    external scalar. The range calculation works for any returning table. -/
theorem cb_image_of (r : ReturnsAt K e f o) (g : Equivalent Q (Links K))
    (p : Spine Q e f o) : cb_target K e ↔ cb_cube Q e f := by
  have graph := exact_graph r g
  have two (d : X) := (g.plus e e e d).symm.trans
    (p.incidence.projective_plus p.moves e e d)
  constructor
  · rintro ⟨u,v,d,k,t⟩
    obtain ⟨x,y,sq,cube⟩ := (cb_range p d).mp ⟨u,v,(graph u v d).mp t⟩
    exact ⟨x,y,d,sq,cube,(two d).mp k⟩
  rintro ⟨x,y,d,sq,cube,k⟩
  obtain ⟨u,_,t⟩ := (cb_column p d).mpr ⟨x,y,sq,cube⟩
  exact ⟨u,e,d,(two d).mpr k,(graph u e d).mpr t⟩

theorem cb_image_start (s : Start Q e f o) :
    cb_target (Dual Q e true) e ↔ cb_cube Q e f := by
  obtain ⟨r,g⟩ := tests_return (dual_tests_start.mpr s)
  exact cb_image_of r g s.1.spine

/-- Without a supplied frame, the comparison holds at every admissible
    second mark. The law supplies at least one such mark. -/
theorem cb_image_law (h : rf_law Q e o) :
    cb_target (Dual Q e true) e ↔ ∀ f, Start Q e f o → cb_cube Q e f := by
  constructor
  · exact fun c _ s => (cb_image_start s).mp c
  intro all
  obtain ⟨f,s⟩ := ev_forward (rf_forward h).1
  exact (cb_image_start s).mpr (all f s)

#print axioms cb_target
#print axioms cb_cube
#print axioms cb_column
#print axioms cb_range
#print axioms cb_image_of
#print axioms cb_image_start
#print axioms cb_image_law
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
