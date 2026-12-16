import ReturnSignedRecord
import ReturnSignedPair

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

/-- Components are signed self-adjoint comparison states. -/
def cs_state (Q : X → X → Prop) (e f : X) (α : (X → Prop) × (X → Prop)) :=
  mc_state Q e f α.1 ∧ mc_state Q e f α.2

def cs_eq (α β : (X → Prop) × (X → Prop)) := sd_eq α.1 β.1 ∧ sd_eq α.2 β.2

def cs_real (Q : X → X → Prop) (e f o : X) (U : X → Prop) := (U, mc_point Q e f o)

def cs_zero (Q : X → X → Prop) (e f o : X) := cs_real Q e f o (mc_point Q e f o)

def cs_one (Q : X → X → Prop) (e f o : X) := cs_real Q e f o (mc_point Q e f e)

def cs_add (Q : X → X → Prop) (e f : X) (α β : (X → Prop) × (X → Prop)) := (mc_sum Q e f α.1 β.1, mc_sum Q e f α.2 β.2)

def cs_neg (Q : X → X → Prop) (e f o : X) (α : (X → Prop) × (X → Prop)) := (mc_neg Q e f o α.1, mc_neg Q e f o α.2)

def cs_conj (Q : X → X → Prop) (e f o : X) (α : (X → Prop) × (X → Prop)) := (α.1, mc_neg Q e f o α.2)

def cs_mul (Q : X → X → Prop) (e f o : X) (α β : (X → Prop) × (X → Prop)) :=
  (mc_sum Q e f (sd_mul Q e f o α.1 β.1) (mc_neg Q e f o (sd_mul Q e f o α.2 β.2)), mc_sum Q e f (sd_mul Q e f o α.1 β.2) (sd_mul Q e f o α.2 β.1))

def cs_norm (Q : X → X → Prop) (e f o : X) (α : (X → Prop) × (X → Prop)) :=
  mc_sum Q e f (sd_mul Q e f o α.1 α.1) (sd_mul Q e f o α.2 α.2)

theorem cs_refl : cs_eq α α := ⟨sd_refl,sd_refl⟩

theorem cs_symm (ab : cs_eq α β) : cs_eq β α := ⟨sd_symm ab.1,sd_symm ab.2⟩

theorem cs_trans (ab : cs_eq α β) (bc : cs_eq β γ) : cs_eq α γ :=
  ⟨sd_trans ab.1 bc.1,sd_trans ab.2 bc.2⟩

theorem cs_valid (a : cs_state Q e f α) (ab : cs_eq α β) : cs_state Q e f β :=
  ⟨sd_state a.1 ab.1,sd_state a.2 ab.2⟩

theorem cs_zero_state (s : Start Q e f o) : cs_state Q e f (cs_zero Q e f o) := ⟨(pm_zero_pos s).1,(pm_zero_pos s).1⟩

theorem cs_one_state (s : Start Q e f o) : cs_state Q e f (cs_one Q e f o) := ⟨(pm_unit_pos s).1,(pm_zero_pos s).1⟩

theorem cs_real_state (s : Start Q e f o) (u : mc_state Q e f U) : cs_state Q e f (cs_real Q e f o U) := ⟨u,(pm_zero_pos s).1⟩

theorem cs_add_state (s : Start Q e f o) (u : cs_state Q e f α) (v : cs_state Q e f β) : cs_state Q e f (cs_add Q e f α β) :=
  ⟨mc_sum_state s u.1 v.1,mc_sum_state s u.2 v.2⟩

theorem cs_conj_state (s : Start Q e f o) (u : cs_state Q e f α) : cs_state Q e f (cs_conj Q e f o α) := ⟨u.1,mc_neg_state s u.2⟩

theorem cs_neg_state (s : Start Q e f o) (u : cs_state Q e f α) : cs_state Q e f (cs_neg Q e f o α) :=
  ⟨mc_neg_state s u.1,mc_neg_state s u.2⟩

theorem cs_mul_state (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : cs_state Q e f α) (v : cs_state Q e f β) : cs_state Q e f (cs_mul Q e f o α β) :=
  ⟨mc_sum_state s (sd_product h s nh u.1 v.1) (mc_neg_state s (sd_product h s nh u.2 v.2)),
   mc_sum_state s (sd_product h s nh u.1 v.2) (sd_product h s nh u.2 v.1)⟩

#print axioms cs_state
#print axioms cs_eq
#print axioms cs_real
#print axioms cs_zero
#print axioms cs_one
#print axioms cs_add
#print axioms cs_neg
#print axioms cs_conj
#print axioms cs_mul
#print axioms cs_norm
#print axioms cs_refl
#print axioms cs_symm
#print axioms cs_trans
#print axioms cs_valid
#print axioms cs_zero_state
#print axioms cs_one_state
#print axioms cs_real_state
#print axioms cs_add_state
#print axioms cs_conj_state
#print axioms cs_neg_state
#print axioms cs_mul_state
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
