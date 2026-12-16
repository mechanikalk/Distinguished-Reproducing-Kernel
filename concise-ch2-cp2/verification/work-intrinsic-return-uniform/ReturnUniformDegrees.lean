import ReturnUniformNormalize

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


variable {P R U V A B T : X → X → Prop}

theorem uf_degree_power (p : Spine Q e f o) (x : X) (n : Nat) (z : X) :
    Projective.power Q e x n z ↔ Power Q e f x n z := by
  induction n generalizing z with
  | zero => exact Iff.rfl
  | succ n ih =>
    exact exists_congr fun w => and_congr (ih w) (p.incidence.projective_times p.moves w x z)

/-- An interior point and its opposite test the exponents independently.
    The witness and every power comparison live on the original names. -/
theorem uf_degrees (h : gr_return Q e o M) :
    ∃ x a t d z, UnitInterior Q x ∧ UnitInterior Q a ∧ x≠o ∧
      IntrinsicSum Q x a o ∧ Projective.form Q e true x x t ∧
      Dual Q e true x x d ∧ Dual Q e false a x z ∧ Projective.times Q e d z e ∧
      ∀ m n : Nat, (Projective.power Q e t m d ∧
        ∃ u, Projective.power Q e t n u ∧ Projective.times Q e u z e) ↔
        (m=3 ∧ n=3) := by
  obtain ⟨p,Y,R,G,E,F,O,b,sep,de,do',st,_⟩ := ir_iff.mp (ex_reconstruct (gr_exact.mp h))
  obtain ⟨r,eq,_⟩ := sx_dual st
  let A := Dual R E true
  have j : Bridge Q (Links A) G :=
    ⟨b.left,b.right,fun dx dy => (b.edge dx dy).trans (eq _ _)⟩
  have s : DistinctAxis (Links A) E :=
    fun _ row => sep _ _ (fun i => (eq _ i).trans ((row i).trans (eq _ i).symm))
  obtain ⟨X',B,T,D,Z,ix,ia,nx,sum,form,pos,neg,mul,test⟩ := kc_ball (sh_derive r).1
  obtain ⟨x,dx⟩ := j.right X'
  obtain ⟨a,da⟩ := j.right B
  obtain ⟨t,dt⟩ := j.right T
  obtain ⟨d,dd⟩ := j.right D
  obtain ⟨z,dz⟩ := j.right Z
  have q := r.spine
  have times {u : X} {v : Y} (du : G u v) : Projective.times Q e u z e ↔ Times (Links A) E F v Z E :=
    (ir_carry_times p s j de du dz de).trans (q.incidence.projective_times q.moves _ _ _)
  have power (n : Nat) {u : X} {v : Y} (du : G u v) : Projective.power Q e t n u ↔
      Power (Links A) E F T n v :=
    (ir_carry_power p s j de n dt du).trans (uf_degree_power q _ _ _)
  refine ⟨x,a,t,d,z,(dc_interior_map j h.1.1 dx).mpr ix,
    (dc_interior_map j h.1.1 da).mpr ia,?_,(ir_carry_sum j dx da do').mpr sum,
    (ir_carry_form p s j de true dx dx dt).mpr form,
    (ir_carry_dual p (show DistinctAxis R E from fun _ row => sep _ _ row) b de true dx dx dd).mpr pos,
    (ir_carry_dual p s j de false da dx dz).mpr ((sh_exact r _ _ _).mp neg),
    (times dd).mpr mul,?_⟩
  · rintro rfl
    exact nx (sep _ _ (b.same_row dx do'))
  intro m n
  refine Iff.trans ?_ (test m n)
  exact and_congr (power m dd) (ir_carry_exists j fun du => and_congr (power n du) (times du))

#print axioms uf_degree_power
#print axioms uf_degrees
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
