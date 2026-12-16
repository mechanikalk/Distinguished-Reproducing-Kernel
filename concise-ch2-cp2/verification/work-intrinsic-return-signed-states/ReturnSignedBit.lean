import ReturnSignedDomain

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

/-- Close zero together with the unit whenever the proposition holds. -/
def sd_bit (Q : X → X → Prop) (e f o : X) (P : Prop) :=
  mc_hull Q e f (lub_binary o e P)

theorem sd_bit_one (s : Start Q e f o) {P : Prop} (yes : P) :
    sd_eq (sd_bit Q e f o P) (mc_point Q e f e) := by
  have p := s.1.spine
  have top := lub_binary_bound s (adjoint_unit p) (lub_unit_positive s) P
  have unit : sd_bit Q e f o P e := mc_in (adjoint_unit p) (.inr ⟨rfl,yes⟩)
  exact fun _ => ⟨fun x => x.2 e top,mc_down s (pm_binary_pos s P).1 unit⟩

theorem sd_bit_read (h : rf_law Q e o) (s : Start Q e f o) (P : Prop) :
    sd_bit Q e f o P e ↔ ¬ ¬ P := by
  have fe := adjoint_unit s.1.spine
  constructor
  · intro hit no
    exact lub_absurd s (lub_unit_positive s) (((pm_binary_zero s P).mpr no e).mp hit)
  intro nn
  exact pm_member_stable h s (pm_binary_pos s P).1 fe (fun miss => nn (fun yes =>
    miss (mc_in fe (.inr ⟨rfl,yes⟩))))

theorem sd_bit_top (h : rf_law Q e o) (s : Start Q e f o) (P : Prop) :
    sd_eq (sd_bit Q e f o P) (mc_point Q e f e) ↔ ¬ ¬ P := by
  constructor
  · intro eq
    exact (sd_bit_read h s P).mp ((eq e).mpr (norm_refl s.1.spine (adjoint_unit s.1.spine).1))
  exact fun nn => sd_stable h s (pm_binary_pos s P).1 (pm_unit_pos s).1
    (fun bad => nn (fun yes => bad (sd_bit_one s yes)))

theorem sd_bit_eq (h : rf_law Q e o) (s : Start Q e f o) (P B : Prop) :
    sd_eq (sd_bit Q e f o P) (sd_bit Q e f o B) ↔ (¬ ¬ P ↔ ¬ ¬ B) := by
  refine ⟨fun eq => (sd_bit_read h s P).symm.trans ((eq e).trans (sd_bit_read h s B)),?_⟩
  intro eq
  apply sd_stable h s (pm_binary_pos s P).1 (pm_binary_pos s B).1
  intro bad
  have no : ¬ P := fun yes => bad (sd_trans (sd_bit_one s yes)
    (sd_symm ((sd_bit_top h s B).mpr (eq.mp (fun n => n yes)))))
  exact bad (sd_trans ((pm_binary_zero s P).mpr no)
    (sd_symm ((pm_binary_zero s B).mpr (fun b => eq.mpr (fun n => n b) no))))

/-- The bit for a conjunction is the recovered product. This is valid
    even if some bounded comparison states are frozen. -/
theorem sd_and (h : rf_law Q e o) (s : Start Q e f o) (P B : Prop) :
    sd_eq (pm_mul Q e f o (sd_bit Q e f o P) (sd_bit Q e f o B)) (sd_bit Q e f o (P ∧ B)) := by
  have u := pm_binary_pos s P
  have v := pm_binary_pos s B
  apply sd_stable h s (pm_pos s u v).1 (pm_binary_pos s (P ∧ B)).1
  intro bad
  have no : ¬ P := by
    intro yes
    have eq := (sd_bit_eq h s B (P ∧ B)).mpr
      ⟨fun nb notBoth => nb (fun b => notBoth ⟨yes,b⟩),fun both n => both (fun j => n j.2)⟩
    exact bad (fun x => (pm_comm s).trans ((pm_congr (fun _ => Iff.rfl) (sd_bit_one s yes) x).trans
      ((pm_one h s v).trans (eq x))))
  have zero := (pm_binary_zero s (P ∧ B)).mpr (fun j => no j.1)
  exact bad (fun x => (pm_comm s).trans ((pm_congr (fun _ => Iff.rfl) ((pm_binary_zero s P).mpr no) x).trans
    ((pm_zero_mul s v).trans (zero x).symm)))

theorem sd_bit_square (h : rf_law Q e o) (s : Start Q e f o) (P : Prop) :
    sd_eq (pm_mul Q e f o (sd_bit Q e f o P) (sd_bit Q e f o P)) (sd_bit Q e f o P) :=
  sd_trans (sd_and h s P P) ((sd_bit_eq h s (P ∧ P) P).mpr
    ⟨fun nn no => nn (fun j => no j.1),fun nn no => nn (fun p => no ⟨p,p⟩)⟩)

#print axioms sd_bit
#print axioms sd_bit_one
#print axioms sd_bit_read
#print axioms sd_bit_top
#print axioms sd_bit_eq
#print axioms sd_and
#print axioms sd_bit_square
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
