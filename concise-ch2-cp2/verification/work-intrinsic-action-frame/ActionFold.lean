import ActionSelection
import ReturnTransition

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l j' q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {k s : X}

namespace ActionFrame
open SymReturn
open ExtensionTest
open OrbitTest
open SymmetryTest
open RankTest
open MotionTest
open ReflectionTest
open Marks
open Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

variable {F : X → X → X}

theorem again (h : Active K e f o) (eq : Agree K L) : Active L e f o := by
  obtain ⟨r,m⟩ := (ActionFrame.criterion K).mp h
  obtain ⟨d,val⟩ := dual_tests_datum.mp r.datum
  have edge := eq.edges
  have s : ReturnsAt L e f o := datum_returns_at (dual_tests_datum.mpr
    ⟨move_tests d edge,fun x y z => (eq x y z).symm.trans
      ((val x y z).trans (edge.dual e true x y z))⟩)
  have same : Equivalent (Links K) (Links L) := fun a b =>
    or_congr (edge a b) (edge b a)
  have partners := r.source.same_partners s.source same
  refine ⟨?_,s.rawSwap,s.2,?_⟩
  · intro x
    obtain ⟨v,D,cp,xv,fixed,U,tr,⟨a,b,l,p,q⟩,test⟩ := h.1 x
    have t := (r.coupled_iff D).mp cp
    have tl : Transport L D := ⟨t.1,t.2.1,fun {i j k w} u v z =>
      (eq i j z).symm.trans ((t.2.2 u v z).trans (eq k w z))⟩
    have left (y) := (assignments_along eq e U o e y).1
    exact ⟨v,D,(s.coupled_iff D).mpr tl,xv,fun al => fixed ((aligned_change same e x).mpr al),
      U,(trace_congr eq e U).mp tr,⟨a,b,(left a).mp l,(partners e b).mp p,(same a b).mp q⟩,
      fun i j u v w => test i j ((left i).mpr u) ((partners e j).mpr v) ((same i j).mpr w)⟩
  intro U tr
  obtain ⟨x,y,q⟩ := h.2.2.2 U ((trace_congr eq e U).mpr tr)
  have a := (redo_along eq e U).edges
  exact ⟨x,y,(or_congr (a x y) (a y x)).mp q⟩

/- Every admissible step re-establishes the hypotheses at its output.
   The operator and the marks are the same ones at the next stage. -/
theorem step (h : Active K e f o) (tr : MotionTest.Trace (Links K) e U) :
    let S := Redo K e U
    Agree K S ∧ Active S e f o ∧ MotionTest.Trace (Links S) e U ∧
    VerifiedBit S (Active S e f o) := by
  obtain ⟨r,m⟩ := (ActionFrame.criterion K).mp h
  have a := restored r m tr
  have s := again h a
  exact ⟨a,s,(trace_congr a e U).mp tr,((source_on_agreement r a).verified _).mpr s⟩

theorem iterate_relation (h : Active K e f o) (A : Nat → X → X → X → Prop)
    (start : Agree K (A 0))
    (run : ∀ n, ∃ U, MotionTest.Trace (Links (A n)) e U ∧
      Agree (Redo (A n) e U) (A (Nat.succ n))) (n : Nat) :
    Agree K (A n) ∧ Active (A n) e f o ∧ IntrinsicChart (A n) e f o ∧
      VerifiedBit (A n) (Active (A n) e f o) ∧
      VerifiedBit (A n) (∀ L : X → X → X → Prop, Active L e f o →
        ∀ U, MotionTest.Trace (Links L) e U → Active (Redo L e U) e f o) := by
  have eq : Agree K (A n) := by
    induction n with
    | zero => exact start
    | succ k ih =>
      obtain ⟨_,tr,s⟩ := run k
      have back := (step (again h ih) tr).1
      exact fun x y z => (ih x y z).trans ((back x y z).trans (s x y z))
  have q := again h eq
  have src := (active_frame.mp q).1
  exact ⟨eq,q,src.intrinsic_chart,(src.verified _).mpr q,
    (src.verified _).mpr (fun _ g _ t => (step g t).2.1)⟩

#print axioms again
#print axioms step
#print axioms iterate_relation

end ActionFrame
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
