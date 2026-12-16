import ReturnComplexGramProduct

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

/-- The complex Lagrange identity on arbitrary pairs of comparison states.
    The Gram determinant is the squared norm of the two by two determinant. -/
theorem cs_gram_identity (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (u : cs_state Q e f α) (v : cs_state Q e f β)
    (w : cs_state Q e f γ) (j : cs_state Q e f δ) :
    sd_eq (mc_sum Q e f (cs_norm Q e f o (cs_pair Q e f o α β γ δ))
        (cs_norm Q e f o (cs_add Q e f (cs_mul Q e f o α δ)
          (cs_neg Q e f o (cs_mul Q e f o β γ)))))
      (pm_mul Q e f o (cs_length Q e f o α β) (cs_length Q e f o γ δ)) :=
  sd_trans (cs_gram_balance h s nh
      (cs_mul_state h s nh u (cs_conj_state s w)) (cs_mul_state h s nh v (cs_conj_state s j))
      (cs_mul_state h s nh u j) (cs_mul_state h s nh v w) (cs_gram_cross h s nh u v w j).1)
    (cs_gram_product h s nh u v w j)

/-- Cauchy inequality as inclusion of the two cuts. -/
theorem cs_gram_le (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (u : cs_state Q e f α) (v : cs_state Q e f β)
    (w : cs_state Q e f γ) (j : cs_state Q e f δ) :
    ∀ x, cs_norm Q e f o (cs_pair Q e f o α β γ δ) x →
      pm_mul Q e f o (cs_length Q e f o α β) (cs_length Q e f o γ δ) x := by
  have det := cs_add_state s (cs_mul_state h s nh u j)
    (cs_neg_state s (cs_mul_state h s nh v w))
  have p := cs_norm_pos h s nh (cs_pair_state h s nh u v w j)
  exact fun x hx => (cs_gram_identity h s nh u v w j x).mp
    (pm_sum_above s p (cs_norm_pos h s nh det) x hx)

theorem cs_gram_diff_zero (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (u : cs_state Q e f α) (v : cs_state Q e f β) :
    cs_eq (cs_add Q e f α (cs_neg Q e f o β)) (cs_zero Q e f o) ↔ cs_eq α β := by
  constructor
  · intro zero
    exact cs_add_cancel h s nh (cs_neg_state s v) u v
      (cs_trans (cs_add_comm s) (cs_trans zero
        (cs_trans (cs_symm (cs_add_neg h s nh v)) (cs_add_comm s))))
  intro ab
  exact cs_trans (cs_add_congr ab cs_refl) (cs_add_neg h s nh v)

/-- Equality in Cauchy's inequality is exactly equality of the two
    cross products, including when an entire row vanishes. -/
theorem cs_gram_equal (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (u : cs_state Q e f α) (v : cs_state Q e f β)
    (w : cs_state Q e f γ) (j : cs_state Q e f δ) :
    sd_eq (cs_norm Q e f o (cs_pair Q e f o α β γ δ))
      (pm_mul Q e f o (cs_length Q e f o α β) (cs_length Q e f o γ δ)) ↔
      cs_eq (cs_mul Q e f o α δ) (cs_mul Q e f o β γ) := by
  have ad := cs_mul_state h s nh u j
  have bc := cs_mul_state h s nh v w
  have det := cs_add_state s ad (cs_neg_state s bc)
  have zero := (cs_anisotropic h s nh det).trans (cs_gram_diff_zero h s nh ad bc)
  have p := (cs_norm_pos h s nh (cs_pair_state h s nh u v w j)).1
  have eq := cs_gram_identity h s nh u v w j
  constructor
  · intro same
    apply zero.mp
    exact sd_cancel h s nh p (cs_norm_pos h s nh det).1 (pm_zero_pos s).1
      (sd_trans eq (sd_trans (sd_symm same) (fun _ => (mc_sum_zero s p).symm)))
  intro same
  exact sd_trans (fun _ => (mc_sum_zero s p).symm)
    (sd_trans (sd_add sd_refl (sd_symm (zero.mpr same))) eq)

/-- Pairing against a row of squared length at most one contracts
    the squared radius. This includes the closed unit boundary. -/
theorem cs_gram_contract (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (u : cs_state Q e f α) (v : cs_state Q e f β)
    (w : cs_state Q e f γ) (j : cs_state Q e f δ)
    (k : lub_upper Q e f (cs_length Q e f o γ δ) e) :
    ∀ x, cs_norm Q e f o (cs_pair Q e f o α β γ δ) x → cs_length Q e f o α β x := by
  intro x hx
  have le := cs_gram_le h s nh u v w j x hx
  exact (pm_one h s (cs_length_pos h s nh u v)).mp
    (pm_sub (fun _ t => t) k.2 x le)

/-- The very same scalar witnessing the first row's strict bound
    witnesses the bound on the squared norm of the pairing. -/
theorem cs_gram_inside (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (u : cs_state Q e f α) (v : cs_state Q e f β)
    (w : cs_state Q e f γ) (j : cs_state Q e f δ)
    (i : cs_inside Q e f (cs_length Q e f o α β))
    (k : cs_inside Q e f (cs_length Q e f o γ δ)) :
    cs_inside Q e f (cs_norm Q e f o (cs_pair Q e f o α β γ δ)) := by
  obtain ⟨t,top,te⟩ := i
  obtain ⟨r,bound,re⟩ := k
  have p := s.1.spine
  have one : lub_upper Q e f (cs_length Q e f o γ δ) e :=
    ⟨adjoint_unit p,fun x hx => norm_trans p s.from_contact (bound.2 x hx) (lub_le s re)⟩
  exact ⟨t,⟨top.1,fun x hx => top.2 x (cs_gram_contract h s nh u v w j one x hx)⟩,te⟩

#print axioms cs_gram_identity
#print axioms cs_gram_le
#print axioms cs_gram_diff_zero
#print axioms cs_gram_equal
#print axioms cs_gram_contract
#print axioms cs_gram_inside
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
