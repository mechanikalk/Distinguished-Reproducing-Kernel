import ReturnSubplaneOps
import ReturnSubplaneGrid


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

theorem gp_form (s : Start Q e f o) (t : Start R E F O)
    (m : gp_axis Q e f R E F T) (sign : Bool)
    (g : gp_grid Q e f R E F T x x') (j : gp_grid Q e f R E F T y y') (l : T z z') :
    Projective.form Q e sign x y z ↔ Projective.form R E sign x' y' z' := by
  refine gp_test m (form_value s.1.spine sign x y)
    (form_value t.1.spine sign x' y') ?_ l
  rintro v w vw ⟨a,k,r⟩
  obtain ⟨b,ab⟩ := gp_total m k.1
  refine ⟨b,(gp_grid_pair s t m g j ab).mp k,?_⟩
  cases sign with
  | true => exact (gp_plus s t m (gp_one m) ab vw).mp r
  | false => exact (gp_plus s t m ab vw (gp_one m)).mp r

theorem gp_form_axis (s : Start Q e f o) {sign : Bool} (a : Projective.form Q e sign x y z) :
    Radial Q e z := by
  obtain ⟨_,r,_,u⟩ := form_value s.1.spine sign x y
  exact (u _ a).symm ▸ r

theorem gp_denom (s : Start Q e f o) (t : Start R E F O)
    (m : gp_axis Q e f R E F T) (sign : Bool)
    (g : gp_grid Q e f R E F T x x') (j : gp_grid Q e f R E F T y y') (l : T z z') :
    Projective.denom Q e sign x y z ↔ Projective.denom R E sign x' y' z' := by
  refine gp_test m (denom_value s.1.spine sign x y)
    (denom_value t.1.spine sign x' y') ?_ l
  rintro v w vw ⟨a,k,b,r,p⟩
  obtain ⟨_,aa⟩ := gp_total m (gp_form_axis s k)
  obtain ⟨_,bb⟩ := gp_total m (gp_form_axis s r)
  exact ⟨_,(gp_form s t m sign g g aa).mp k,_,(gp_form s t m sign j j bb).mp r,
    (gp_times s t m aa bb vw).mp p⟩

/-- The metric is partial for the minus sign. Its domain is reflected
    even for a proper image. -/
theorem gp_domain (s : Start Q e f o) (t : Start R E F O)
    (m : gp_axis Q e f R E F T) (sign : Bool)
    (g : gp_grid Q e f R E F T x x') (j : gp_grid Q e f R E F T y y') :
    Projective.domain Q e sign x y ↔ Projective.domain R E sign x' y' := by
  obtain ⟨d,r,u,l⟩ := denom_value s.1.spine sign x y
  obtain ⟨d',dd⟩ := gp_total m r
  have v := (gp_denom s t m sign g j dd).mp u
  have eq := gp_origin s t m dd
  constructor
  · rintro ⟨z,a,b⟩
    obtain rfl := l z a
    exact ⟨_,v,fun p => b (eq.mpr p)⟩
  rintro ⟨z,a,b⟩
  obtain ⟨_,_,_,only⟩ := denom_value t.1.spine sign x' y'
  have yz := (only _ v).trans (only _ a).symm
  exact ⟨d,u,fun p => b (yz ▸ eq.mp p)⟩

#print axioms gp_form
#print axioms gp_form_axis
#print axioms gp_denom
#print axioms gp_domain
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
