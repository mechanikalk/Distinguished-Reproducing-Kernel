import ReturnGeoEntry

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


/-- A row difference exists even when the two endpoints coincide. -/
theorem nr_probe_chord (p : Spine Q e f o) (x y : X) :
    ∃ z, IntrinsicSum Q y z x := by
  have op := Seed.moves p.incidence p.moves
  obtain ⟨_,_,gx⟩ := p.cover x
  obtain ⟨_,_,gy⟩ := p.cover y
  obtain ⟨c,ac⟩ := op.solve p.origin gy.1 gx.1
  obtain ⟨d,bd⟩ := op.solve p.origin gy.2.1 gx.2.1
  have plus := p.incidence.projective_plus p.moves
  obtain ⟨z,gz⟩ := p.incidence.make p.moves ((plus _ _ _).mpr ac).2.1 ((plus _ _ _).mpr bd).2.1
  exact ⟨z,(p.incidence.intrinsic_sum p.moves _ _ _).mp ⟨_,_,_,_,_,_,gy,gz,ac,bd,gx⟩⟩

/-- A difference that cannot distinguish its own endpoints is zero. -/
theorem nr_probe_separate (p : Spine Q e f o) (sum : IntrinsicSum Q y z x)
    (xz : Projective.pairing Q e x z a) (yz : Projective.pairing Q e y z a) :
    SameRow Q x y := by
  have op := Seed.moves p.incidence p.moves
  obtain ⟨_,_,zz,_⟩ := pair_value p z z
  obtain ⟨_,s⟩ := op.sum_exists p.origin yz.1 zz.1
  obtain rfl := pair_unique p (add_first p sum yz zz s) xz
  have zero := op.cancel p.origin s (op.plus_zero yz.1 p.origin)
  have quiet : Origin Q z := diagonal_null p (zero ▸ zz)
  obtain rfl := p.pin quiet
  intro t
  obtain ⟨_,_,yt,_⟩ := pair_value p y t
  exact (pair_hit p (add_first p sum yt (pair_zero_left p t)
    (op.plus_zero yt.1 p.origin))).trans (pair_hit p yt).symm

theorem nr_probe_project (r : ReturnsAt K e f o) (A : Vec3) (w : Vec) :
    let p := r.spine
    eqc (joint_positive p A (Zc p,w)) (ordered_h p A.2 w) := by
  intro p
  have R := polar_code_equivalence (Links K) e
  obtain ⟨_,swap,add0,_⟩ := polar_code_laws r
  have z := R.trans (polar_code_prod p (R.refl A.1) (joint_zeros p).1) (joint_mul_zero p A.1).1
  exact R.trans (polar_code_sum p z (R.refl _))
    (R.trans (swap _ _) (add0 _))

theorem nr_probe_shadow (r : ReturnsAt K e f o) {A B : Vec3}
    (ha : ordered_eq2 (ordered_geometry_point r.spine x) A.2)
    (hb : ordered_eq2 (ordered_geometry_point r.spine y) B.2)
    (sum : IntrinsicSum (Links K) y z x) :
    let p := r.spine
    let q := (Zc p,ordered_geometry_point p z)
    eqc (joint_positive p A q) (joint_positive p B q) ↔ ordered_eq2 A.2 B.2 := by
  intro p q
  have R := polar_code_equivalence (Links K) e
  have P := ordered_pair (Links K) e
  let w := ordered_geometry_point p z
  have a := nr_probe_project r A w
  have b := nr_probe_project r B w
  constructor
  · intro test
    have h := R.trans (R.symm a) (R.trans test b)
    obtain ⟨t,xt,yt⟩ := R.trans (ordered_h_congr p ha (P.refl w))
      (R.trans h (R.symm (ordered_h_congr p hb (P.refl w))))
    obtain ⟨row,_,dot⟩ := ordered_geometry_coordinates p
    have eq := nr_probe_separate p sum ((dot x z t).mp xt) ((dot y z t).mp yt)
    exact P.trans (P.symm ha) (P.trans ((row x y).mp eq) hb)
  intro eq
  exact R.trans a (R.trans (ordered_h_congr p eq (P.refl w)) (R.symm b))

#print axioms nr_probe_chord
#print axioms nr_probe_separate
#print axioms nr_probe_project
#print axioms nr_probe_shadow
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
