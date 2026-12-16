import ReturnComplexBase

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


variable {L : X → X → X → Prop}
variable {s n g : X}


variable {A B : X → X → X → X → Prop} {r q : X}

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}
variable {V W Z P H J A₁ B₁ A₂ B₂ : X → Prop}
variable {α β γ δ ε ζ : (X → Prop) × (X → Prop)}

/-- The sum of the two negatives cancels the original sum.
    Cancellation therefore identifies it with the reflected cut. -/
theorem cs_neg_sum (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (u : mc_state Q e f U) (v : mc_state Q e f V) :
    sd_eq (mc_neg Q e f o (mc_sum Q e f U V))
      (mc_sum Q e f (mc_neg Q e f o U) (mc_neg Q e f o V)) := by
  have a := mc_sum_state s u v
  have b := mc_neg_state s u
  have c := mc_neg_state s v
  apply sd_cancel h s nh a (mc_neg_state s a) (mc_sum_state s b c)
  have small : sd_eq (mc_sum Q e f (mc_point Q e f o) (mc_point Q e f o))
      (mc_point Q e f o) := fun _ => mc_sum_zero s (pm_zero_pos s).1
  exact sd_trans (fun _ => sd_inv h s nh a)
    (sd_symm (sd_trans (sd_shuffle s u v b c)
      (sd_trans (sd_add (fun _ => sd_inv h s nh u) (fun _ => sd_inv h s nh v)) small)))

/-- Expansion of both scalar rows gives the two products column by column. -/
theorem cs_distrib (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (u : cs_state Q e f α) (v : cs_state Q e f β) (w : cs_state Q e f γ) :
    cs_eq (cs_mul Q e f o (cs_add Q e f α β) γ)
      (cs_add Q e f (cs_mul Q e f o α γ) (cs_mul Q e f o β γ)) := by
  constructor
  · have a := sd_product h s nh u.2 w.2
    have b := sd_product h s nh v.2 w.2
    have neg := sd_trans (sd_neg_congr (sd_distrib h s nh u.2 v.2 w.2))
      (cs_neg_sum h s nh a b)
    exact sd_trans (sd_add (sd_distrib h s nh u.1 v.1 w.1) neg)
      (sd_shuffle s (sd_product h s nh u.1 w.1) (sd_product h s nh v.1 w.1)
        (mc_neg_state s a) (mc_neg_state s b))
  exact sd_trans (sd_add (sd_distrib h s nh u.1 v.1 w.2) (sd_distrib h s nh u.2 v.2 w.1))
    (sd_shuffle s (sd_product h s nh u.1 w.2) (sd_product h s nh v.1 w.2)
      (sd_product h s nh u.2 w.1) (sd_product h s nh v.2 w.1))

#print axioms cs_neg_sum
#print axioms cs_distrib
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
