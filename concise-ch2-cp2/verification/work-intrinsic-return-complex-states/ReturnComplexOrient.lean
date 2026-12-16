import ReturnComplexStep
import ReturnComplexGram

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

theorem cs_step_pole (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) :
    cs_step Q e f o (cs_neg Q e f o (cs_one Q e f o)) (cs_one Q e f o) (cs_zero Q e f o) ∧
      ∀ β, cs_state Q e f β → ¬ cs_step Q e f o (cs_neg Q e f o (cs_one Q e f o)) β (cs_one Q e f o) := by
  have e1 := cs_one_state s
  have z := cs_zero_state s
  have u := cs_neg_state s e1
  have w := cs_weight_state h s nh u
  have a : cs_eq (cs_weight Q e f o (cs_neg Q e f o (cs_one Q e f o))) (cs_zero Q e f o) :=
    cs_trans (cs_cube_congr h s nh (cs_add_state s e1 u) (cs_add_neg h s nh e1))
      (cs_absorb h s nh (cs_mul_state h s nh z z))
  refine ⟨(cs_forward_iff h s nh u).mpr a,?_⟩
  intro β v j
  exact cs_not_zero s (cs_trans (cs_symm j) (cs_trans (cs_mul_comm h s nh w v)
    (cs_trans (cs_mul_congr h s nh v w cs_refl a) (cs_absorb h s nh v))))

theorem cs_reverse (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : cs_state Q e f α) (a : cs_inside Q e f (cs_norm Q e f o α)) :
    ∃ δ, cs_state Q e f δ ∧ cs_step Q e f o (cs_neg Q e f o α) δ (cs_one Q e f o) ∧
      ∀ ε, cs_state Q e f ε → cs_step Q e f o (cs_neg Q e f o α) ε (cs_one Q e f o) → cs_eq ε δ := by
  have v := cs_neg_state s u
  have live := cs_cube_live h s nh (cs_add_state s (cs_one_state s) v) (cs_margin h s nh u a)
  obtain ⟨δ,d,j,_,uniq⟩ := (cs_inverse h s nh (cs_weight_state h s nh v)).mp live
  exact ⟨δ,d,j,uniq⟩

/-- The two sections of one scale relation for interior points of
    the completed plane. Both use the same pairing and unit. -/
theorem cs_two_sections (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : cs_state Q e f α) (v : cs_state Q e f β) (w : cs_state Q e f γ) (j : cs_state Q e f δ)
    (a : cs_inside Q e f (cs_length Q e f o α β)) (b : cs_inside Q e f (cs_length Q e f o γ δ)) :
    (∃ ε, cs_state Q e f ε ∧ cs_step Q e f o (cs_pair Q e f o α β γ δ) (cs_one Q e f o) ε ∧
      ∀ ζ, cs_step Q e f o (cs_pair Q e f o α β γ δ) (cs_one Q e f o) ζ → cs_eq ζ ε) ∧
    (∃ ε, cs_state Q e f ε ∧ cs_step Q e f o (cs_neg Q e f o (cs_pair Q e f o α β γ δ)) ε (cs_one Q e f o) ∧
      ∀ ζ, cs_state Q e f ζ → cs_step Q e f o (cs_neg Q e f o (cs_pair Q e f o α β γ δ)) ζ (cs_one Q e f o) → cs_eq ζ ε) := by
  have z := cs_pair_state h s nh u v w j
  exact ⟨⟨_,cs_weight_state h s nh z,(cs_forward_iff h s nh z).mpr cs_refl,
    fun _ hit => cs_symm ((cs_forward_iff h s nh z).mp hit)⟩,
    cs_reverse h s nh z (cs_gram_inside h s nh u v w j a b)⟩

#print axioms cs_step_pole
#print axioms cs_reverse
#print axioms cs_two_sections
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
