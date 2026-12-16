import ReturnNormProbeChord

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


/-- Both spatial outputs can be realized by rows. Use their directed
    difference as the sole test direction in the mixed adjoint identity. -/
def nr_probe_mixed (p : Spine Q e f o)
    (s v t : polar_code_carrier Q e × polar_code_carrier Q e) :=
  let U := (polar_code_one Q e,Zc p)
  let z := (Zc p,U)
  let C := ordered_compact p
  let B := ordered_boost p
  let P := joint_positive p
  let g := ordered_geometry_point p
  ∃ a b w, ordered_eq2 (g a) (C s (B U z)).2 ∧ ordered_eq2 (g b) (B v (C t z)).2 ∧
    IntrinsicSum Q b w a ∧
    let q := (Zc p,g w)
    eqc (P (C s (B U z)) q) (ng p (P z (C t (B v q))))

theorem nr_probe_iff (r : ReturnsAt K e f o) (s v t : Vec) :
    let p := r.spine
    let U := (Ec,Zc p)
    let z := (Zc p,U)
    let C := ordered_compact p
    let B := ordered_boost p
    nr_probe_mixed p s v t ↔ ordered_eq2 (C s (B U z)).2 (B v (C t z)).2 := by
  intro p U z C B
  let P := joint_positive p
  let g := ordered_geometry_point p
  have R := polar_code_equivalence (Links K) e
  have read (q : Vec3) : eqc (P (B v (C t z)) q) (ng p (P z (C t (B v q)))) :=
    R.trans (joint_realize r false v (C t z) q).1 (joint_realize r true t z (B v q)).1
  constructor
  · rintro ⟨a,b,w,ha,hb,gap,test⟩
    exact (nr_probe_shadow r (A:=C s (B U z)) (B:=B v (C t z)) ha hb gap).mp
      (R.trans test (R.symm (read (Zc p,g w))))
  intro eq
  have onto := (ordered_geometry_coordinates p).2.1
  obtain ⟨a,ha⟩ := onto (C s (B U z)).2
  obtain ⟨b,hb⟩ := onto (B v (C t z)).2
  obtain ⟨w,gap⟩ := nr_probe_chord p a b
  have same := (nr_probe_shadow r (A:=C s (B U z)) (B:=B v (C t z)) ha hb gap).mpr eq
  exact ⟨a,b,w,ha,hb,gap,R.trans same (read (Zc p,g w))⟩

theorem nr_probe_pin (r : ReturnsAt K e f o) {u : Vec}
    (test : nr_probe_mixed r.spine u (Ec,Zc r.spine) u) :
    let p := r.spine
    let U := (Ec,Zc p)
    eqc (polar_code_star p u.1) (ng p u.1) ∧
    eqc (ng p (ordered_h p U u)) u.1 ∧ eqc u.2 (Zc p) := by
  intro p U
  let a := ng p (ordered_h p U u)
  have R := polar_code_equivalence (Links K) e
  have P := ordered_pair (Links K) e
  obtain ⟨_,_,_,_,_,_,mul1,_⟩ := polar_code_laws r
  obtain ⟨unit,first⟩ := ordered_mark r
  have scaled : ordered_eq2 u (ordered_scale p a U) :=
    P.trans (P.symm (ordered_one r unit u)) ((nr_probe_iff r _ _ _).mp test)
  have val : eqc u.1 a := R.trans scaled.1 (mul1 a)
  have flipped := R.trans val (polar_code_opposite p (first u))
  exact ⟨R.trans (R.symm (polar_code_neg_neg r (polar_code_star p u.1)))
    (R.symm (polar_code_opposite p flipped)),R.symm val,R.trans scaled.2 (joint_mul_zero p a).1⟩

theorem nr_probe_single (r : ReturnsAt K e f o) (u : Vec) :
    nr_probe_mixed r.spine u (Ec,Zc r.spine) u ↔ ge_samples r.spine u := by
  constructor
  · intro test
    obtain ⟨sk,_,off⟩ := nr_probe_pin r test
    exact (ge_samples_iff r u).mpr ⟨sk,off⟩
  exact fun test => (nr_probe_iff r _ _ _).mpr (ge_probe_motion r test)

#print axioms nr_probe_mixed
#print axioms nr_probe_iff
#print axioms nr_probe_pin
#print axioms nr_probe_single
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
