import ReturnComplexInverse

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

/-- The common pairing on the two-coordinate chart. -/
def cs_pair (Q : X → X → Prop) (e f o : X) (α β γ δ : (X → Prop) × (X → Prop)) :=
  cs_add Q e f (cs_mul Q e f o α (cs_conj Q e f o γ)) (cs_mul Q e f o β (cs_conj Q e f o δ))

def cs_length (Q : X → X → Prop) (e f o : X) (α β : (X → Prop) × (X → Prop)) := mc_sum Q e f (cs_norm Q e f o α) (cs_norm Q e f o β)

/-- A witnessed upper comparison, strictly below the original unit. -/
def cs_inside (Q : X → X → Prop) (e f : X) (U : X → Prop) :=
  ∃ t, lub_upper Q e f U t ∧ NormLess Q e t e

theorem cs_pair_state (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : cs_state Q e f α) (v : cs_state Q e f β) (w : cs_state Q e f γ) (j : cs_state Q e f δ) :
    cs_state Q e f (cs_pair Q e f o α β γ δ) :=
  cs_add_state s (cs_mul_state h s nh u (cs_conj_state s w))
    (cs_mul_state h s nh v (cs_conj_state s j))

theorem cs_length_pos (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : cs_state Q e f α) (v : cs_state Q e f β) : mc_pos Q e f o (cs_length Q e f o α β) :=
  pm_sum_pos s (cs_norm_pos h s nh u) (cs_norm_pos h s nh v)

theorem cs_diagonal (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : cs_state Q e f α) (v : cs_state Q e f β) :
    cs_eq (cs_pair Q e f o α β α β) (cs_real Q e f o (cs_length Q e f o α β)) :=
  cs_trans (cs_add_congr (cs_factor h s nh u) (cs_factor h s nh v))
    ⟨sd_refl,fun _ => mc_sum_zero s (pm_zero_pos s).1⟩

theorem cs_plane_anisotropic (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : cs_state Q e f α) (v : cs_state Q e f β) :
    sd_eq (cs_length Q e f o α β) (mc_point Q e f o) ↔ cs_eq α (cs_zero Q e f o) ∧ cs_eq β (cs_zero Q e f o) :=
  (cs_sum_zero s (cs_norm_pos h s nh u) (cs_norm_pos h s nh v)).trans
    (and_congr (cs_anisotropic h s nh u) (cs_anisotropic h s nh v))

theorem cs_hermitian (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : cs_state Q e f α) (v : cs_state Q e f β) (w : cs_state Q e f γ) (j : cs_state Q e f δ) :
    cs_eq (cs_conj Q e f o (cs_pair Q e f o α β γ δ)) (cs_pair Q e f o γ δ α β) := by
  have flip : ∀ {a b}, cs_state Q e f a → cs_state Q e f b → cs_eq (cs_conj Q e f o (cs_mul Q e f o a (cs_conj Q e f o b))) (cs_mul Q e f o b (cs_conj Q e f o a)) := by
    intro a b p q
    have i := cs_conj_state s p
    have k := cs_conj_state s q
    exact cs_trans (cs_star_mul h s nh p k)
      (cs_trans (cs_mul_congr h s nh i (cs_conj_state s k) cs_refl (cs_star_star s q))
        (cs_mul_comm h s nh i q))
  exact cs_trans (cs_star_add h s nh (cs_mul_state h s nh u (cs_conj_state s w))
    (cs_mul_state h s nh v (cs_conj_state s j))) (cs_add_congr (flip u w) (flip v j))

#print axioms cs_pair
#print axioms cs_length
#print axioms cs_inside
#print axioms cs_pair_state
#print axioms cs_length_pos
#print axioms cs_diagonal
#print axioms cs_plane_anisotropic
#print axioms cs_hermitian
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
