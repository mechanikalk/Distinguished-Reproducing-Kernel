import ReturnProdCancel
import ReturnProdCube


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
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}

variable {V W Z : X → Prop}

def pm_third (Q : X → X → Prop) (e f o : X) (U : X → Prop) :=
  pm_mul Q e f o (pm_mul Q e f o U U) U

theorem pm_zero_mul (s : Start Q e f o) (u : mc_pos Q e f o U) :
    pm_mul Q e f o U (mc_point Q e f o) x ↔ mc_point Q e f o x := by
  have p := s.1.spine
  have prod := pm_pos s u (pm_zero_pos s)
  obtain ⟨b,ub⟩ := u.1.2.1
  have oz : lub_upper Q e f (mc_point Q e f o) o := ⟨adjoint_zero p,fun _ i => i⟩
  exact ⟨fun hit => hit.2 o (pm_bound s ub oz (p.times_zero_right ub.1.1)),
    mc_down s prod.1 prod.2⟩

theorem pm_third_pos (s : Start Q e f o) (u : mc_pos Q e f o U) :
    mc_pos Q e f o (pm_third Q e f o U) := pm_pos s (pm_pos s u u) u

theorem pm_absorb (h : rf_law Q e o) (s : Start Q e f o)
    (u : mc_pos Q e f o U) (v : mc_pos Q e f o V)
    (w : mc_pos Q e f o W) (z : mc_pos Q e f o Z)
    (inv : ∀ t, pm_mul Q e f o W Z t ↔ mc_point Q e f e t) :
    pm_mul Q e f o (pm_mul Q e f o U W) (pm_mul Q e f o V Z) x ↔ pm_mul Q e f o U V x := by
  have rev : ∀ t, pm_mul Q e f o Z W t ↔ mc_point Q e f e t :=
    fun t => (pm_comm s).trans (inv t)
  have inner : ∀ t, pm_mul Q e f o W (pm_mul Q e f o V Z) t ↔ V t :=
    fun t => (pm_congr (fun a => Iff.rfl (a := W a)) (fun _ => pm_comm s) t).trans
      (pm_undo h s z v w rev)
  exact (pm_assoc s u w (pm_pos s v z)).trans (pm_congr (fun _ => Iff.rfl) inner x)

theorem pm_third_inv (h : rf_law Q e o) (s : Start Q e f o)
    (u : mc_pos Q e f o U) (v : mc_pos Q e f o V)
    (inv : ∀ t, pm_mul Q e f o U V t ↔ mc_point Q e f e t) :
    ∀ x, pm_mul Q e f o (pm_third Q e f o U) (pm_third Q e f o V) x ↔ mc_point Q e f e x :=
  fun x => (pm_absorb h s (pm_pos s u u) (pm_pos s v v) u v inv).trans
    ((pm_absorb h s u v u v inv).trans (inv x))

theorem pm_cross_unit (h : rf_law Q e o) (s : Start Q e f o)
    (u : mc_pos Q e f o U) (v : mc_pos Q e f o V)
    (inv : ∀ t, pm_mul Q e f o U V t ↔ mc_point Q e f e t) :
    U e ↔ ∀ x, V x → mc_point Q e f e x := by
  have p := s.1.spine
  constructor
  · intro ue x vx
    have i : ∀ a, mc_point Q e f e a → U a := fun _ => mc_down s u.1 ue
    exact (inv x).mp (pm_sub i (fun _ a => a) x ((pm_comm s).mpr ((pm_one h s v).mpr vx)))
  intro j
  exact (pm_one h s u).mp (pm_sub (fun _ a => a) j e
    ((inv e).mpr (norm_refl p (adjoint_unit p).1)))

theorem pm_unit_cube (h : rf_law Q e o) (s : Start Q e f o) (u : mc_pos Q e f o U) :
    U e ↔ pm_third Q e f o U e := by
  have p := s.1.spine
  have ee := p.unit_right (adjoint_unit p).1
  exact pm_cube h s u e e e (lub_le s (lub_unit_positive s)) ee ee

/-- U is the positive factor, W the gap to the ball boundary, A and B the
    squared radii. The two evaluations both give V. -/
def pm_channels (Q : X → X → Prop) (e f o : X) (V U W A B : X → Prop) :=
  mc_pos Q e f o V ∧ mc_pos Q e f o U ∧ mc_pos Q e f o W ∧
  mc_pos Q e f o A ∧ mc_pos Q e f o B ∧ pm_live Q e o W ∧
  (∀ x, mc_sum Q e f (mc_point Q e f e) A x ↔ U x) ∧
  (∀ x, mc_sum Q e f W B x ↔ mc_point Q e f e x) ∧
  (∀ x, pm_mul Q e f o U W x ↔ mc_point Q e f e x) ∧
  (∀ x, pm_third Q e f o U x ↔ V x) ∧
  (∀ x, pm_mul Q e f o (pm_third Q e f o W) V x ↔ mc_point Q e f e x)

#print axioms pm_third
#print axioms pm_zero_mul
#print axioms pm_third_pos
#print axioms pm_absorb
#print axioms pm_third_inv
#print axioms pm_cross_unit
#print axioms pm_unit_cube
#print axioms pm_channels
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
