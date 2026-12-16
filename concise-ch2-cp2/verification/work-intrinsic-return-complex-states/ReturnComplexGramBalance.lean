import ReturnComplexGramPolar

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

/-- The pairing and determinant have matching mixed products.
    Interchanging the two middle factors proves the identity before
    taking the real coordinate. -/
theorem cs_gram_cross (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (u : cs_state Q e f α) (v : cs_state Q e f β)
    (w : cs_state Q e f γ) (j : cs_state Q e f δ) :
    cs_eq (cs_mul Q e f o (cs_mul Q e f o α (cs_conj Q e f o γ))
        (cs_conj Q e f o (cs_mul Q e f o β (cs_conj Q e f o δ))))
      (cs_mul Q e f o (cs_mul Q e f o α δ) (cs_conj Q e f o (cs_mul Q e f o β γ))) := by
  have b := cs_conj_state s v
  have c := cs_conj_state s w
  have d := cs_conj_state s j
  have flip := cs_trans (cs_star_mul h s nh v d)
    (cs_trans (cs_mul_congr h s nh b (cs_conj_state s d) cs_refl (cs_star_star s j))
      (cs_mul_comm h s nh b j))
  have endpair := cs_trans (cs_mul_comm h s nh c b) (cs_symm (cs_star_mul h s nh v w))
  exact cs_trans (cs_mul_congr h s nh (cs_mul_state h s nh u c)
      (cs_conj_state s (cs_mul_state h s nh v d)) cs_refl flip)
    (cs_trans (cs_shuffle h s nh u c j b)
      (cs_mul_congr h s nh (cs_mul_state h s nh u j)
        (cs_mul_state h s nh c b) cs_refl endpair))

/-- Cancel the two mixed terms with their negatives. -/
theorem cs_gram_cancel (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (u : mc_state Q e f U) (v : mc_state Q e f V) (w : mc_state Q e f W) :
    sd_eq (mc_sum Q e f (mc_sum Q e f U (mc_sum Q e f W W))
        (mc_sum Q e f V (mc_sum Q e f (mc_neg Q e f o W) (mc_neg Q e f o W))))
      (mc_sum Q e f U V) := by
  have twice := mc_sum_state s w w
  have cancel := sd_trans (sd_add (Q:=Q) (e:=e) (f:=f) (sd_refl (U:=mc_sum Q e f W W))
      (sd_symm (cs_neg_sum h s nh w w))) (fun _ => sd_inv h s nh twice)
  have neg := mc_neg_state s w
  exact sd_trans (sd_shuffle s u twice v (mc_sum_state s neg neg))
    (sd_trans (sd_add sd_refl cancel) (fun _ => mc_sum_zero s (mc_sum_state s u v)))

/-- When the real mixed terms agree, adding the squared norm of a
    difference to that of the first sum leaves four squared norms. -/
theorem cs_gram_balance (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (u : cs_state Q e f α) (v : cs_state Q e f β)
    (w : cs_state Q e f γ) (j : cs_state Q e f δ)
    (cross : sd_eq (cs_mul Q e f o α (cs_conj Q e f o β)).1
      (cs_mul Q e f o γ (cs_conj Q e f o δ)).1) :
    sd_eq (mc_sum Q e f (cs_norm Q e f o (cs_add Q e f α β))
        (cs_norm Q e f o (cs_add Q e f γ (cs_neg Q e f o δ))))
      (mc_sum Q e f (cs_length Q e f o α β) (cs_length Q e f o γ δ)) := by
  have dot := (cs_mul_state h s nh u (cs_conj_state s v)).1
  have neg := sd_trans (cs_gram_minus h s nh w j) (sd_neg_congr (sd_symm cross))
  have left := cs_gram_polar h s nh u v sd_refl
  have right := cs_gram_polar h s nh w (cs_neg_state s j) neg
  have clean : sd_eq (cs_length Q e f o γ (cs_neg Q e f o δ)) (cs_length Q e f o γ δ) :=
    sd_add sd_refl (cs_gram_neg_norm h s nh j)
  exact sd_trans (sd_add left (sd_trans right (sd_add clean sd_refl)))
    (cs_gram_cancel h s nh (cs_length_pos h s nh u v).1 (cs_length_pos h s nh w j).1 dot)

#print axioms cs_gram_cross
#print axioms cs_gram_cancel
#print axioms cs_gram_balance
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
