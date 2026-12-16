import ReturnSignedIdem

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

/-- A test only on the nonnegative multiplicative idempotents. -/
def sd_fixed (Q : X → X → Prop) (e f o : X) :=
  ∀ U, mc_pos Q e f o U → sd_eq (pm_mul Q e f o U U) U → mc_real Q e f U

theorem sd_fixed_unbounded (h : rf_law Q e o) (s : Start Q e f o)
    (test : sd_fixed Q e f o) : hr_unbounded Q e f := by
  intro b fb high
  have p := s.1.spine
  have bound : lub_upper Q e f (Projective.Mark Q e) b := ⟨fb,high⟩
  obtain ⟨u,still⟩ := sd_mark_freeze s bound
  obtain ⟨x,fx,eq⟩ := test _ u (sd_mark_idem h s bound)
  have ez := sd_cancel_of_inv s u.1 (pm_unit_pos s).1 (pm_zero_pos s).1
    (sd_principal_inv s fx eq) (fun t => (still t).trans (mc_sum_zero s u.1).symm)
  exact lub_absurd s (lub_unit_positive s) ((ez e).mp (norm_refl p (adjoint_unit p).1))

theorem sd_fixed_iff (h : rf_law Q e o) (s : Start Q e f o) :
    sd_fixed Q e f o ↔ hr_unbounded Q e f ∧ (∀ P : Prop, ¬ P ∨ ¬ ¬ P) := by
  constructor
  · intro test
    exact ⟨sd_fixed_unbounded h s test,(sd_bit_present h s).mp
      (fun P => test _ (pm_binary_pos s P) (sd_bit_square h s P))⟩
  rintro ⟨nh,wem⟩ U u idem
  obtain ⟨x,fx,eq⟩ := (sd_bit_present h s).mpr wem (U e)
  exact ⟨x,fx,sd_trans (sd_idem h s nh u idem) eq⟩

/-- Both constraints are used. The idempotents force uniqueness of a
    survivor as well as the logic required for arbitrary comparison sets.
    The nested interval condition asks only for existence. -/
theorem sd_joint (h : rf_law Q e o) (s : Start Q e f o) :
    (∀ U, mc_state Q e f U → mc_real Q e f U) ↔ hr_hit Q e o ∧ sd_fixed Q e f o := by
  have line := (sd_representation h s).trans (sd_direct h s)
  have split := hr_split (Q:=Q) (e:=e) (o:=o)
  constructor
  · intro all
    exact ⟨(split.mp (line.mp all).1).1,fun _ u _ => all _ u.1⟩
  rintro ⟨hit,test⟩
  obtain ⟨nh,wem⟩ := (sd_fixed_iff h s).mp test
  exact line.mpr ⟨split.mpr ⟨hit,(hr_single_iff h s).mpr nh⟩,wem⟩

theorem sd_selection (p : rf_solution Q e K L) (m : cx_frame K e R E F O) :
    pm_local K e ↔ hr_hit R E O ∧ sd_fixed R E F O :=
  (sd_local_iff p).trans ((sd_frame_representation p m).symm.trans (sd_joint m.1 m.2.1))

theorem sd_closed (p : rf_solution Q e K L) (m : cx_frame K e R E F O) :
    rv_closed K ↔ hr_hit R E O ∧ sd_fixed R E F O :=
  (sd_all_iff p).trans ((sd_local_iff p).symm.trans (sd_selection p m))

#print axioms sd_fixed
#print axioms sd_fixed_unbounded
#print axioms sd_fixed_iff
#print axioms sd_joint
#print axioms sd_selection
#print axioms sd_closed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
