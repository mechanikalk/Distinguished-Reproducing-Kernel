import OrderedGeometryPoint

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Ordered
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
open Release RayCycle RowsTurn PolarCode
open NativeIncidencePlane (Power)

local notation "Sc" => polar_code_carrier Q e
local notation "Rc" => polar_code_carrier (Links K) e
local notation "eqc" => polar_code_eq

variable {C : polar_code_carrier Q e} {A : polar_code_carrier (Links K) e} {D : X → X → Prop}

/-- Exact compact transport preserves the unpowered form in either
    signature. Recover the pairing from all probes before changing signs. -/
theorem ordered_geometry_form (r : ReturnsAt K e f o) (tr : Transport K D)
    (sign : Bool) : Transport (Projective.form (Links K) e sign) D := by
  have probes := (r.source.transport_probes D).mp tr
  refine ⟨tr.1,tr.2.1,?_⟩
  intro x y u v xu yv t
  exact exists_congr fun a => and_congr (probe_pair r.spine (probes.2.2 xu yv) a) Iff.rfl

theorem ordered_geometry_dual (r : ReturnsAt K e f o) (tr : Transport K D)
    (sign : Bool) :
    Transport (Dual (Links K) e sign) D ∧
    Transport (Projective.kernel (Links K) e sign) D := by
  have form := ordered_geometry_form r tr sign
  refine ⟨⟨tr.1,tr.2.1,?_⟩,⟨tr.1,tr.2.1,?_⟩⟩
  · intro x y u v xu yv t
    exact exists_congr fun a => and_congr (form.2.2 xu yv a) Iff.rfl
  intro x y u v xu yv t
  exact exists_congr fun a => and_congr (form.2.2 xu yv a) Iff.rfl

/-- The same labels are retained on the full domain, including the
    domain test itself. Each sign retains its own domain. -/
theorem ordered_geometry_metrics (r : ReturnsAt K e f o) (tr : Transport K D)
    (sign : Bool) :
    let Q := Links K
    (∀ x y u v, D x u → D y v → (Projective.domain Q e sign x y ↔ Projective.domain Q e sign u v)) ∧
    (∀ x y u v a b, D x u → D y v →
      (Projective.metric Q e sign x y a b ↔ Projective.metric Q e sign u v a b)) ∧
    Transport (Projective.quadrance Q e sign) D ∧ Transport (Projective.spread Q e sign) D := by
  intro Q
  have form := ordered_geometry_form r tr sign
  have pos := ordered_geometry_form r tr true
  refine ⟨?_,fun _ _ _ _ a b xu yv => axes_metric r.spine pos xu yv sign a b,
    ⟨tr.1,tr.2.1,?_⟩,⟨tr.1,tr.2.1,?_⟩⟩
  · intro x y u v xu yv
    exact exists_congr fun _ => and_congr
      (exists_congr fun a => and_congr (form.2.2 xu xu a)
        (exists_congr fun b => and_congr (form.2.2 yv yv b) Iff.rfl)) Iff.rfl
  · intro x y u v xu yv a
    exact exists_congr fun b => axes_metric r.spine pos xu yv sign a b
  intro x y u v xu yv b
  exact exists_congr fun a => axes_metric r.spine pos xu yv sign a b

/-- Preserve also the intrinsic side quadrance and the spread of
    two rays through the origin. -/
theorem ordered_geometry_rays (r : ReturnsAt K e f o) (tr : Transport K D) :
    Transport (SideQuadrance (Links K) e) D ∧ Transport (RaySpread (Links K) e) D := by
  have probes := (r.source.transport_probes D).mp tr
  have d := Transport.links tr
  refine ⟨⟨tr.1,tr.2.1,?_⟩,⟨tr.1,tr.2.1,?_⟩⟩
  · intro x y u v xu yv t
    constructor
    · rintro ⟨z,sum,zz⟩
      obtain ⟨w,zw⟩ := tr.1 z
      exact ⟨w,push_sum d xu zw yv sum,(probe_pair r.spine (probes.2.2 zw zw) t).mp zz⟩
    rintro ⟨w,sum,ww⟩
    obtain ⟨z,zw⟩ := tr.2.1 w
    exact ⟨z,push_sum d.flip xu zw yv sum,(probe_pair r.spine (probes.2.2 zw zw) t).mpr ww⟩
  intro x y u v xu yv t
  refine exists_congr fun _ => exists_congr fun a => exists_congr fun b =>
    exists_congr fun i => exists_congr fun j => exists_congr fun _ => exists_congr fun _ => ?_
  exact and_congr (probe_pair r.spine (probes.2.2 xu xu) a)
    (and_congr (probe_pair r.spine (probes.2.2 yv yv) b)
      (and_congr (probe_pair r.spine (probes.2.2 xu yv) i)
        (and_congr (probe_pair r.spine (probes.2.2 yv xu) j) Iff.rfl)))

#print axioms ordered_geometry_form
#print axioms ordered_geometry_dual
#print axioms ordered_geometry_metrics
#print axioms ordered_geometry_rays
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Ordered
