import ReturnSingleThird
set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace Concise.TransverseLab.Three
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Joint Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same)
open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open EdgeTest Positive ScriptSign ReversalAxis

open Concise.FieldModel

theorem single_complex :
    let R := Q (F:=Euclid.Complex)
    let M := act (shift (F:=Euclid.Complex))
    (∀ x y, R x y → R y x) ∧ pmx_map R M ∧ M po pe ∧ sgl_axis R pe po ∧
    sx_quiet R pe pf ∧ Bridge R R (act flip) ∧ act flip (pf : Pt Euclid.Complex) pe ∧
    sgl_row R pe (act flip) ∧
    (∀ x, M x po → ent_same R pe pe x x) ∧
    (∀ x u, M x u → (∃ t, Radial R pe t ∧ R u t) ∨ R x pe ∧
      ((Radial R pe x ∧ ent_same R pe pe x x) ∨
        ∃ a V, Bridge R R V ∧ V x a ∧ Radial R pe a)) ∧
    (∀ A B, pmv_pair R A B → ∀ x y u v, A x u → B y v → ent_same R x y u v) ∧
    ¬ sgl_step R pe pf M ∧ (∀ e o N, ¬ sgl_frame R e o N) ∧ ¬ sgl_datum R :=
  single_obstruction ThreeField.three_comm

theorem growth_complex :
    ∃ (x y : Nat → Pt Euclid.Complex) (S : Nat → Pt Euclid.Complex → Prop),
      x 0 = po ∧ (∀ n, act shift (x n) (x (n+1))) ∧
      (∀ j n, x j = x n → j=n) ∧ (∀ j n, y j = y n → j=n) ∧
      (∀ j n, x j ≠ y n) ∧ (∀ j n, Q (x j) (y n) ↔ j=n+1) ∧
      (∀ n z, S n z ↔ ∃ j, j ≤ n ∧ (z=x j ∨ z=y j)) ∧
      ∀ n, (∀ z, S n z → S (n+1) z) ∧
        (∀ z, (S (n+1) z ∧ ¬ S n z) ↔ z=x (n+1) ∨ z=y (n+1)) ∧
        (∀ v w, S n v → S n w →
          ((S (n+1) v ∧ S (n+1) w ∧ Q v w) ↔
           (S n v ∧ S n w ∧ Q v w))) ∧
        ¬ S n (x (n+1)) ∧ S n (y n) ∧ Q (x (n+1)) (y n) := growing

#print axioms single_complex
#print axioms growth_complex
end Concise.TransverseLab.Three
