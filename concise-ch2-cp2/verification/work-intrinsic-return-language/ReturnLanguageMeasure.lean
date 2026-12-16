import ReturnLanguageForms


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

/-- The two signs use the same joint measurement rule. Each
    requires an inverse witness for the denominator. -/
def ptl_metric (Q : X → X → Prop) (e : X) (F : X → X → X → Prop) (x y q t : X) :=
  ∃ d, (∃ a, F x x a ∧ ∃ b, F y y b ∧ ptl_times Q e a b d) ∧
    ∃ r, ptl_inverse Q e d r ∧ ∃ a, F x y a ∧ ∃ b, ptl_star Q e a b ∧
      ∃ c, ptl_times Q e a b c ∧ ptl_times Q e c r t ∧ ptl_minus Q e e t q

theorem ptl_metric_iff (h : fc_basis Q e o) {sign : Bool} {F : X → X → X → Prop}
    (form : Agree F (Projective.form Q e sign)) (x y q t : X) :
    ptl_metric Q e F x y q t ↔ Projective.metric Q e sign x y q t := by
  refine exists_congr fun d => and_congr ?_ (exists_congr fun r =>
    and_congr (ptl_inv h d r) (exists_congr fun a => and_congr (form x y a)
      (exists_congr fun b => and_congr (ptl_conjugate h a b)
        (exists_congr fun c => and_congr (ptl_mul h a b c)
          (and_congr (ptl_mul h c r t) (ptl_sub h e t q))))))
  exact exists_congr fun a => and_congr (form x x a)
    (exists_congr fun b => and_congr (form y y b) (ptl_mul h a b d))

def ptl_cpq (Q : X → X → Prop) (e x y q : X) :=
  ∃ t, ptl_metric Q e (ptl_positive Q e) x y q t

def ptl_cps (Q : X → X → Prop) (e x y t : X) :=
  ∃ q, ptl_metric Q e (ptl_positive Q e) x y q t

def ptl_chq (Q : X → X → Prop) (e x y q : X) :=
  ∃ t, ptl_metric Q e (ptl_negative Q e) x y q t

def ptl_chs (Q : X → X → Prop) (e x y t : X) :=
  ∃ q, ptl_metric Q e (ptl_negative Q e) x y q t

theorem ptl_measure (h : fc_basis Q e o) :
    Agree (ptl_cpq Q e) (Projective.quadrance Q e true) ∧
    Agree (ptl_cps Q e) (Projective.spread Q e true) ∧
    Agree (ptl_chq Q e) (Projective.quadrance Q e false) ∧
    Agree (ptl_chs Q e) (Projective.spread Q e false) :=
  ⟨fun x y q => exists_congr fun t => ptl_metric_iff h (ptl_pos h) x y q t,
    fun x y t => exists_congr fun q => ptl_metric_iff h (ptl_pos h) x y q t,
    fun x y q => exists_congr fun t => ptl_metric_iff h (ptl_neg h) x y q t,
    fun x y t => exists_congr fun q => ptl_metric_iff h (ptl_neg h) x y q t⟩

#print axioms ptl_metric
#print axioms ptl_metric_iff
#print axioms ptl_cpq
#print axioms ptl_cps
#print axioms ptl_chq
#print axioms ptl_chs
#print axioms ptl_measure
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
