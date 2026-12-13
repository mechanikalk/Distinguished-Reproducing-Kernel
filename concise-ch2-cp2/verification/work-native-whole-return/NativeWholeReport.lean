import NativeWholeLevels

/-! The recovery statements at an accepted proof level, including the dependence of selection on full labels. -/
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
variable {K L : X → X → X → Prop}

structure WholeReport (Q : X → X → Prop) (e f i : X) : Prop where
  prior : EchoReport Q e f i
  relation : ∀ (K : X → X → X → Prop) a b o, State.Reproduces K a b o ↔ Datum K a b o
  witness : ∀ (K : X → X → X → Prop) a b o, IncidenceSite (KernelEdges K) a b o →
    Agree K (Feedback K a b o) → (Datum K a b o ↔ ((¬ ¬ K o a a) → K o a a))
  empty : ∀ (K : X → X → X → Prop) a b o, Agree K (Feedback K a b o) → ¬ ¬ Populated K
  site : ∀ (P : X → X → Prop) a b o, State.SharedEdge P a b o ↔
    ∃ K, State.Reproduces K a b o ∧ Equivalent P (KernelEdges K)
  powers : ∀ (P : X → X → Prop) a b o j k h, DualTests P a b o →
    SuccessorPoint P a j → SuccessorPoint P a k → Plus P a b a a h →
    let T := AtIndex P a b o j
    let U := AtIndex P a b o k
    let V := Feedback T a b o
    State.Reproduces V a b o ∧ Equivalent P (KernelEdges V) ∧
    (∀ D, Transport T D ↔ Transport U D) ∧ (∀ D, Transport T D ↔ Transport V D) ∧
    (Agree T U ↔ j=k) ∧ Agree V (Feedback U a b o) ∧
    (Agree T V ↔ Plus P a b h a j)
  decode : ∀ (K : X → X → X → Prop) a b o, State.Reproduces K a b o →
    let P := KernelEdges K
    ShearArithmetic P a b ∧
    ∀ L, ProjectionTable P a b o L →
      ShearDecoder L P a b o ∧ Agree (TableReturn L) L ∧
      Agree (GraphKernel L true) K ∧ Agree (GraphKernel L false) (ReverseValue P a (Renew P a b o))
  support : (∃ j, SupportedOrbit Q e f j ∧ Sweep Q e) ↔
    (∃ o K, State.Reproduces K e f o ∧ Equivalent Q (KernelEdges K)) ∧
      OrbitPlane.Contact Q e f ∧ Cover Q e ∧ Settled Q e

theorem whole_of_echo (h : EchoReport Q e f i) : WholeReport Q e f i :=
  ⟨h,fun _ _ _ _ => State.reproduces_iff,fun _ _ _ _ => feedback_stability,
    fun _ _ _ _ => feedback_nonempty,fun _ _ _ _ => shared_iff,
    fun _ _ _ _ _ _ _ => feedback_selection,fun _ _ _ _ => State.Reproduces.decode,
    return_support_iff⟩

theorem whole_report (h : Three Q e f i) : WholeReport Q e f i :=
  whole_of_echo (echo_report h)

theorem whole_read {n : Nat} (key : Numeral Q e f (levels Q e f i n).count x)
    (out : WithOrbit Q e f i x) : WholeReport Q e f i :=
  whole_of_echo (echo_read key out)

#print axioms WholeReport
#print axioms whole_of_echo
#print axioms whole_report
#print axioms whole_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile
