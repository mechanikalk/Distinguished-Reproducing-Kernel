import ReturnSubplaneGrid
import ReturnSubplaneLift
import ReturnSubplaneRigidity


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
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}

/-- A complex coordinate whose two fixed components are generated. -/
def gp_complex (Q : X → X → Prop) (e f o i x : X) : Prop :=
  ∃ a b, Cartesian Q e f i x a b ∧ cb_constructible Q e f o a ∧ cb_constructible Q e f o b

/-- Two such complex coordinates in the chosen grid. -/
def gp_point (Q : X → X → Prop) (e f o i x : X) : Prop :=
  ∃ a b, Grid Q e f a b x ∧ gp_complex Q e f o i a ∧ gp_complex Q e f o i b

theorem gp_oriented (h : rf_law Q e o) (s : Start Q e f o)
    (k : rf_law R E O) (t : Start R E F O) (a : ge_exhaustive Q e f o)
    (ph : AxialPhase Q e f o i) (pk : AxialPhase R E F O I) :
    ∃ T, gp_axis Q e f R E F T ∧ T i I ∧
      ∀ W, gp_axis Q e f R E F W → W i I → ∀ x y, W x y ↔ T x y := by
  have u := ge_pair_match h s k t
  have m := gp_lift_start s t ph pk a u
  have p := gp_lift_phase s t ph pk u
  exact ⟨_,m,p,fun _ w j => gp_rigid_phase s t a w m ph j p⟩

theorem gp_exists (h : rf_law Q e o) (s : Start Q e f o)
    (k : rf_law R E O) (t : Start R E F O) (a : ge_exhaustive Q e f o) :
    ∃ T, gp_axis Q e f R E F T := by
  obtain ⟨_,ph⟩ := cx_phase h s
  obtain ⟨_,pk⟩ := cx_phase k t
  obtain ⟨T,m,_⟩ := gp_oriented h s k t a ph pk
  exact ⟨_,m⟩

theorem gp_fixed_image (h : rf_law Q e o) (s : Start Q e f o)
    (k : rf_law R E O) (t : Start R E F O) (a : ge_exhaustive Q e f o)
    (m : gp_axis Q e f R E F T) (v : Adjoint R E F y' y') :
    (∃ x, T x y') ↔ cb_constructible R E F O y' := by
  obtain ⟨_,ph⟩ := cx_phase h s
  obtain ⟨_,pk⟩ := cx_phase k t
  have b := ge_pair_match h s k t
  have n := gp_lift_start s t ph pk a b
  exact (gp_rigid_image h s t a n m y').trans (gp_lift_fixed_image s t ph pk a b v)

theorem gp_scalar_image (h : rf_law Q e o) (s : Start Q e f o)
    (k : rf_law R E O) (t : Start R E F O) (a : ge_exhaustive Q e f o)
    (m : gp_axis Q e f R E F T) (pk : AxialPhase R E F O I) (y : Y) :
    (∃ x, T x y) ↔ gp_complex R E F O I y := by
  obtain ⟨_,ph⟩ := cx_phase h s
  have b := ge_pair_match h s k t
  have n := gp_lift_start s t ph pk a b
  exact (gp_rigid_image h s t a n m y).trans (gp_lift_range s ph b y)

/-- Every orientation has exactly the same point image. -/
theorem gp_image (h : rf_law Q e o) (s : Start Q e f o)
    (k : rf_law R E O) (t : Start R E F O) (a : ge_exhaustive Q e f o)
    (m : gp_axis Q e f R E F T) (pk : AxialPhase R E F O I) (y : Y) :
    (∃ x, gp_grid Q e f R E F T x y) ↔ gp_point R E F O I y := by
  have im := gp_scalar_image h s k t a m pk
  constructor
  · rintro ⟨_,_,_,c,d,_,u,v,w⟩
    exact ⟨c,d,u,(im c).mp ⟨_,v⟩,(im d).mp ⟨_,w⟩⟩
  rintro ⟨c,d,u,v,w⟩
  obtain ⟨b,bc⟩ := (im c).mpr v
  obtain ⟨z,zd⟩ := (im d).mpr w
  have p := s.1.spine
  obtain ⟨x,g⟩ := p.incidence.make p.moves (gp_left m bc) (gp_left m zd)
  exact ⟨x,b,z,c,d,g,u,bc,zd⟩

theorem gp_onto_iff (h : rf_law Q e o) (s : Start Q e f o)
    (k : rf_law R E O) (t : Start R E F O) (a : ge_exhaustive Q e f o)
    (m : gp_axis Q e f R E F T) :
    (∀ y, ∃ x, gp_grid Q e f R E F T x y) ↔ ge_exhaustive R E F O := by
  constructor
  · intro onto y v
    obtain ⟨x,xy⟩ := onto y
    exact (gp_fixed_image h s k t a m v).mp ⟨x,gp_grid_right s t m xy v.1⟩
  intro gen y
  obtain ⟨I,pk⟩ := cx_phase k t
  have p := t.1.spine
  have coeff {z : Y} (rz : Radial R E z) : gp_complex R E F O I z := by
    obtain ⟨u,v,w⟩ := cartesian_exists p (cx_ab t) pk rz
    exact ⟨u,v,w,gen _ w.realPart,gen _ w.imagPart⟩
  obtain ⟨b,c,g⟩ := p.cover y
  exact (gp_image h s k t a m pk y).mpr ⟨b,c,g,coeff g.1,coeff g.2.1⟩

#print axioms gp_complex
#print axioms gp_point
#print axioms gp_oriented
#print axioms gp_exists
#print axioms gp_fixed_image
#print axioms gp_scalar_image
#print axioms gp_image
#print axioms gp_onto_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
