import NativeCompleteDual
import NativeCompleteSolution

/-! Read fixed-point recovery from accepted levels, retaining all four conditions for support. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed Direction
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l m : X}

open Generation Continuity AreaLaw OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open OrbitPlane.Polar.Reproduction.Paired
open OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance

open OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational

open OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection
open OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

structure EchoReport (Q : X → X → Prop) (e f i : X) : Prop where
  prior : OrbitReport Q e f i
  fixed : ∀ (K : X → X → X → Prop) a b o, EchoFixed K a b o ↔ Datum K a b o
  occupied : ∀ (K : X → X → X → Prop) a b o, Agree K (Echo K a b o) → ¬ ¬ Populated K
  selection : ∀ (P : X → X → Prop) a b o j h, DualTests P a b o → SuccessorPoint P a j →
    Plus P a b a a h → let T := AtIndex P a b o j
    EchoFixed (Echo T a b o) a b o ∧ Agree (Echo T a b o) (Renew P a b o) ∧
      (Agree T (Echo T a b o) ↔ Plus P a b h a j)
  decode : ∀ (K : X → X → X → Prop) a b o, EchoFixed K a b o →
    let P := KernelEdges K
    ShearArithmetic P a b ∧
    ShearDecoder (Returned P a b o) P a b o ∧
    ShearDecoder (Residual P a b o) P a b o ∧
    ∀ L, ProjectionTable P a b o L → Agree K (GraphKernel L true) ∧
      Agree (ReverseValue P a (Renew P a b o)) (GraphKernel L false)

theorem echo_report (h : Three Q e f i) : EchoReport Q e f i :=
  ⟨orbit_report h,fun _ _ _ _ => echo_iff,fun _ _ _ _ => echo_nonempty,
    fun _ _ _ _ _ _ => echo_selection,fun _ _ _ _ => echo_decode⟩

theorem OrbitEvidence.echo (ev : OrbitEvidence Q e f i) : EchoReport Q e f i :=
  echo_report ev.1.prior.prior.prior.prior.prior.prior.prior.prior.prior.prior.prior.prior.prior.prior.prior.prior.prior.prior.prior.prior.prior.prior.prior.prior.prior.prior.prior.initial.inputs

theorem echo_read {n : Nat} (key : Numeral Q e f (levels Q e f i n).count x)
    (out : WithOrbit Q e f i x) : EchoReport Q e f i :=
  (orbitBook_read key out).echo

theorem echo_levels : SupportedOrbit Q e f i ∧ Direction.Sweep Q e ↔
    (∃ o K, EchoFixed K e f o ∧ Equivalent Q (KernelEdges K)) ∧
    PhaseImage Q e i ∧ OrbitPlane.Contact Q e f ∧ Continuity.Cover Q e ∧ Continuity.Settled Q e :=
  orbit_levels.trans (and_congr (exists_congr fun _ =>
    (orbit_plane.symm.trans measured_iff).trans echo_exists.symm) Iff.rfl)

#print axioms EchoReport
#print axioms echo_report
#print axioms OrbitEvidence.echo
#print axioms echo_read
#print axioms echo_levels
end Concise.NativeIncidenceDiagram.LocalBook.Profile
