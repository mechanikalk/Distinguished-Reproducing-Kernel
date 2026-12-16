import ReturnSignedOr
import ReturnSignedMark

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
variable {G G' : (X → Prop) → X → Prop}

theorem sd_idem_live (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : mc_pos Q e f o U) (idem : sd_eq (pm_mul Q e f o U U) U)
    (live : pm_live Q e o U) : sd_eq U (mc_point Q e f e) := by
  obtain ⟨V,v,_,inv⟩ := sd_live_inverse h s nh u live
  exact fun x => (pm_undo h s u u v inv).symm.trans
    ((pm_congr (fun _ => Iff.rfl) idem x).trans ((pm_comm s).trans (inv x)))

/-- The unit comparison determines the entire idempotent, without a
    decision between zero and one. -/
theorem sd_idem (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : mc_pos Q e f o U) (idem : sd_eq (pm_mul Q e f o U U) U) :
    sd_eq U (sd_bit Q e f o (U e)) := by
  apply sd_cases h s u.1 (pm_binary_pos s (U e)).1 (pm_live Q e o U)
  · intro live
    have one := sd_idem_live h s nh u idem live
    have ue := (one e).mpr (norm_refl s.1.spine (adjoint_unit s.1.spine).1)
    exact sd_trans one (sd_symm (sd_bit_one s ue))
  intro no
  have zero := (pm_zero_iff h s u).mpr no
  have miss : ¬ U e := fun hit => no ⟨e,hit,lub_unit_positive s⟩
  exact sd_trans zero (sd_symm ((pm_binary_zero s (U e)).mpr miss))

/-- A frozen hull of marks would be an idempotent containing the unit
    and the doubled unit. The bit for its unit comparison contains only
    scalars at most one. -/
theorem sd_idem_iff (h : rf_law Q e o) (s : Start Q e f o) :
    hr_unbounded Q e f ↔
      ∀ U, mc_pos Q e f o U → sd_eq (pm_mul Q e f o U U) U → sd_eq U (sd_bit Q e f o (U e)) := by
  refine ⟨fun nh _ => sd_idem h s nh,?_⟩
  intro all
  apply sd_idem_bound h s
  exact fun _ u idem hit => sd_trans (all _ u idem) (sd_bit_one s hit)

theorem sd_no_freeze_idem (h : rf_law Q e o) (s : Start Q e f o) :
    (∀ U, mc_state Q e f U → sd_eq (mc_sum Q e f U (mc_point Q e f e)) U → False) ↔
    (∀ U, mc_pos Q e f o U → sd_eq (pm_mul Q e f o U U) U → sd_eq U (sd_bit Q e f o (U e))) :=
  (sd_no_freeze_iff s).symm.trans (sd_idem_iff h s)

/-- The intrinsic signed idempotents are exactly the comparison bits. -/
theorem sd_signed_idem (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : mc_state Q e f U) :
    sd_eq (sd_mul Q e f o U U) U ↔ sd_eq U (sd_bit Q e f o (U e)) := by
  constructor
  · intro idem
    have pos : mc_pos Q e f o U := ⟨u,(idem o).mp (sd_square h s nh u).2⟩
    exact sd_idem h s nh pos (sd_trans (sd_symm (sd_positive h s nh pos pos)) idem)
  intro eq
  have b := pm_binary_pos s (U e)
  exact sd_trans (sd_congr h s nh u u eq eq) (sd_trans (sd_positive h s nh b b)
    (sd_trans (sd_bit_square h s (U e)) (sd_symm eq)))

#print axioms sd_idem_live
#print axioms sd_idem
#print axioms sd_idem_iff
#print axioms sd_no_freeze_idem
#print axioms sd_signed_idem
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
