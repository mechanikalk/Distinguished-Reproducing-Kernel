import ReturnNormProbeMixed
import ReturnNormProbeEdge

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

local notation "Rc" => polar_code_carrier (Links K) e
local notation "eqc" => polar_code_eq
local notation "Vec" => (Rc × Rc)
local notation "Vec3" => (Rc × Rc × Rc)
local notation "Zc" => polar_code_zero
local notation "Ec" => polar_code_one (Links K) e
local notation "ng" => polar_code_neg


/-- A single skew comparison at the adaptive chord replaces the two
    fixed probes. One surviving edge of the original incidence table
    replaces the independent square condition. -/
theorem nr_probe_local (r : ReturnsAt K e f o) (u : Vec) :
    let p := r.spine
    let U := (Ec,Zc p)
    let T := ordered_geometry_action p u.1
    (nr_probe_mixed p u U u ∧
      ∃ x y a b, Links K x y ∧ T x a ∧ T y b ∧ Links K a b) ↔
    ordered_phase p u.1 ∧ ordered_eq2 u (ordered_scale p u.1 U) := by
  intro p U T
  have R := polar_code_equivalence (Links K) e
  obtain ⟨_,_,_,_,_,_,mul1,_⟩ := polar_code_laws r
  constructor
  · rintro ⟨test,edge⟩
    obtain ⟨sk,_,off⟩ := nr_probe_pin r test
    exact ⟨(nr_probe_normal r sk).mpr edge,R.symm (mul1 _),
      R.trans off (R.symm (joint_mul_zero p u.1).1)⟩
  rintro ⟨ph,s⟩
  exact ⟨(nr_probe_single r u).mpr ((ge_samples_iff r u).mpr
    ⟨ph.1,R.trans s.2 (joint_mul_zero p u.1).1⟩),(nr_probe_normal r ph.1).mp ph⟩

/-- The mixed law alone identifies one skew scalar for the whole
    direction map, even for a candidate that has no regularity laws. -/
theorem nr_probe_scale (r : ReturnsAt K e f o) {d : Vec → Vec}
    (test : ∀ v, nr_probe_mixed r.spine (d v) v (d (Ec,Zc r.spine))) :
    let p := r.spine
    let a := (d (Ec,Zc p)).1
    eqc (polar_code_star p a) (ng p a) ∧
    ∀ v, ordered_eq2 (d v) (ordered_scale p a v) := by
  intro p a
  let U := (Ec,Zc p)
  obtain ⟨sk,val,_⟩ := nr_probe_pin r (test U)
  refine ⟨sk,?_⟩
  intro v
  have P := ordered_pair (Links K) e
  exact P.trans (P.symm (ordered_one r (ordered_mark r).1 (d v)))
    (P.trans ((nr_probe_iff r _ _ _).mp (test v)) (ordered_scale_congr p val (P.refl v)))

/-- A first-order geometric criterion for the full multiplication
    laws. The mixed probe holds one leg and its input fixed. The
    candidate image only has to preserve one original incidence. -/
theorem nr_probe_products (r : ReturnsAt K e f o) (d : Vec → Vec) :
    let p := r.spine
    let U := (Ec,Zc p)
    let T := ordered_geometry_image p d
    ordered_products p d ↔
      (∀ v, nr_probe_mixed p (d v) v (d U)) ∧
      ∃ x y a b, Links K x y ∧ T x a ∧ T y b ∧ Links K a b := by
  intro p U T
  constructor
  · intro good
    have tr := (ordered_geometry_to_rows r good).1.1
    obtain ⟨a,ea,_⟩ := px_contact r
    obtain ⟨u,eu⟩ := tr.1 e
    obtain ⟨v,av⟩ := tr.1 a
    exact ⟨fun v => (nr_probe_iff r _ _ _).mpr (good.1 v U (Zc p,U)).2,
      e,a,u,v,ea,eu,av,((Transport.links tr).edge eu av).mp ea⟩
  rintro ⟨test,x,y,a,b,xy,xa,yb,ab⟩
  obtain ⟨sk,scaled⟩ := nr_probe_scale r test
  have graph := ordered_geometry_image_scale p d scaled
  have phase := (nr_probe_normal r sk).mpr
    ⟨x,y,a,b,xy,(graph x a).mp xa,(graph y b).mp yb,ab⟩
  exact (ordered_read r d).mpr ⟨phase,scaled⟩

#print axioms nr_probe_local
#print axioms nr_probe_scale
#print axioms nr_probe_products
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
