import RadialGrowthEntry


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

/-- The positive square root of the compact diagonal form.
    A diagonal pairing witnesses its sign without an order primitive. -/
def dc_root (Q : X → X → Prop) (e x a : X) :=
  (∃ z, Projective.pairing Q e z z a) ∧ ∃ h, Projective.form Q e true x x h ∧
    Projective.times Q e a a h

/-- Keep the direction. The positive factor takes the new point
    back to the original point. -/
def dc_map (Q : X → X → Prop) (e x u : X) :=
  ∃ a, dc_root Q e x a ∧ ProjectiveScale Q e a u x

theorem dc_root_iff (r : ReturnsAt K e f o)
    (hx : Projective.form (Links K) e true x x h) :
    dc_root (Links K) e x a ↔ SquareValue (Links K) e f a ∧ Times (Links K) e f a a h := by
  obtain ⟨p,anc,_⟩ := geometry r
  have mul := p.incidence.projective_times p.moves
  constructor
  · rintro ⟨⟨z,zz⟩,u,form,aa⟩
    obtain ⟨_,_,_,one⟩ := form_value p true x x
    obtain rfl := (one u form).trans (one h hx).symm
    exact ⟨diagonal_square p anc zz,(mul _ _ _).mp aa⟩
  rintro ⟨sq,aa⟩
  obtain ⟨z,zz,_⟩ := perpendicular_square p anc x sq
  exact ⟨⟨z,zz⟩,h,hx,(mul _ _ _).mpr aa⟩

theorem dc_root_live (r : ReturnsAt K e f o) (rx : dc_root (Links K) e x a) :
    SquareValue (Links K) e f a ∧ ¬ Origin (Links K) a := by
  obtain ⟨p,anc,_⟩ := geometry r
  obtain ⟨⟨z,zz⟩,h,⟨u,xx,add⟩,aa⟩ := rx
  have nh := norm_sum_live p (unit_square p) (diagonal_square p anc xx) p.unit
    ((p.incidence.projective_plus p.moves _ _ _).mp add)
  exact ⟨diagonal_square p anc zz,(live_factors p aa nh).1⟩

theorem dc_root_unique (r : ReturnsAt K e f o)
    (a' : dc_root (Links K) e x a) (b' : dc_root (Links K) e x b) : a=b := by
  obtain ⟨p,_,ab,_⟩ := geometry r
  obtain ⟨_,_,hx,_⟩ := form_value p true x x
  obtain ⟨sa,aa⟩ := (dc_root_iff r hx).mp a'
  obtain ⟨sb,bb⟩ := (dc_root_iff r hx).mp b'
  exact ordered_heat_root_unique p ab sa sb aa bb

/-- Pointwise equivalence. The map is defined at x precisely when
    the (3,2) response exists there. -/
theorem dc_response (r : ReturnsAt K e f o) (x : X) :
    (∃ u, dc_map (Links K) e x u) ↔ ∃ w, Temperature.Response K e f x 3 2 w := by
  have p := r.spine
  obtain ⟨d,_,hx,_⟩ := form_value p true x x
  obtain ⟨n,xx,add⟩ := hx
  have test := ordered_heat_point r xx ((p.incidence.projective_plus p.moves _ _ _).mp add)
  have form : Projective.form (Links K) e true x x d := ⟨n,xx,add⟩
  apply Iff.trans _ test.symm
  constructor
  · rintro ⟨_,a,h,_⟩
    exact ⟨a,(dc_root_iff r form).mp h⟩
  rintro ⟨a,root⟩
  have ra := (dc_root_iff r form).mpr root
  obtain ⟨_,pair⟩ := script_sign_linked_scale r (norm_square_fixed p root.1).1 (dc_root_live r ra).2
  obtain ⟨u,ux⟩ := pair.1.2.1 x
  exact ⟨u,a,ra,ux⟩

theorem dc_selection (r : ReturnsAt K e f o) :
    script_sign_history K ↔ (∃ x y u v, K x y u ∧ K y x v ∧ u≠v) ∧
      ∀ x, ∃ y, dc_map (Links K) e x y := by
  apply (script_sign_history_iff r).trans
  constructor
  · intro j
    have heat := (positive_ladder_iff r).mp ((positive_joint_iff r).mp j).2
    exact ⟨j.1,fun x => (dc_response r x).mpr (heat x)⟩
  rintro ⟨h,g⟩
  exact ⟨h,o,e,r.1.1,(positive_ladder_iff r).mpr (fun x => (dc_response r x).mp (g x))⟩

#print axioms dc_root
#print axioms dc_map
#print axioms dc_root_iff
#print axioms dc_root_live
#print axioms dc_root_unique
#print axioms dc_response
#print axioms dc_selection
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
