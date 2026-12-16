import ReturnComplexGramBalance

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

/-- Recover the product of two sums by collecting like factors. -/
theorem cs_gram_collect (h : rf_law Q e o) (s : Start Q e f o)
    (u : mc_pos Q e f o U) (v : mc_pos Q e f o V)
    (w : mc_pos Q e f o W) (z : mc_pos Q e f o Z) :
    sd_eq (mc_sum Q e f
        (mc_sum Q e f (pm_mul Q e f o U W) (pm_mul Q e f o V Z))
        (mc_sum Q e f (pm_mul Q e f o U Z) (pm_mul Q e f o V W)))
      (pm_mul Q e f o (mc_sum Q e f U V) (mc_sum Q e f W Z)) := by
  have row : ∀ {A}, mc_pos Q e f o A →
      sd_eq (mc_sum Q e f (pm_mul Q e f o A W) (pm_mul Q e f o A Z))
        (pm_mul Q e f o A (mc_sum Q e f W Z)) := by
    intro A a
    exact sd_trans (sd_add (fun _ => pm_comm s) (fun _ => pm_comm s))
      (sd_trans (fun _ => (pm_distrib h s w z a).symm) (fun _ => pm_comm s))
  have swap := sd_shuffle s (pm_pos s u w).1 (pm_pos s v z).1 (pm_pos s u z).1 (pm_pos s v w).1
  exact sd_trans swap (sd_trans (sd_add (row u) (sd_trans (sd_commute s) (row v)))
    (fun _ => (pm_distrib h s u v (pm_sum_pos s w z)).symm))

theorem cs_gram_pair_norm (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (u : cs_state Q e f α) (v : cs_state Q e f β) :
    sd_eq (cs_norm Q e f o (cs_mul Q e f o α (cs_conj Q e f o β)))
      (pm_mul Q e f o (cs_norm Q e f o α) (cs_norm Q e f o β)) :=
  sd_trans (cs_norm_mul h s nh u (cs_conj_state s v))
    (pm_congr (fun _ => Iff.rfl) (cs_gram_star_norm h s nh v))

/-- The sum of squared norms of the four products is the product of
    the squared lengths of the two input rows. -/
theorem cs_gram_product (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (u : cs_state Q e f α) (v : cs_state Q e f β)
    (w : cs_state Q e f γ) (j : cs_state Q e f δ) :
    sd_eq (mc_sum Q e f
        (cs_length Q e f o (cs_mul Q e f o α (cs_conj Q e f o γ))
          (cs_mul Q e f o β (cs_conj Q e f o δ)))
        (cs_length Q e f o (cs_mul Q e f o α δ) (cs_mul Q e f o β γ)))
      (pm_mul Q e f o (cs_length Q e f o α β) (cs_length Q e f o γ δ)) :=
  sd_trans (sd_add
      (sd_add (cs_gram_pair_norm h s nh u w) (cs_gram_pair_norm h s nh v j))
      (sd_add (cs_norm_mul h s nh u j) (cs_norm_mul h s nh v w)))
    (cs_gram_collect h s (cs_norm_pos h s nh u) (cs_norm_pos h s nh v)
      (cs_norm_pos h s nh w) (cs_norm_pos h s nh j))

#print axioms cs_gram_collect
#print axioms cs_gram_pair_norm
#print axioms cs_gram_product
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
