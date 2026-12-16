import ReturnProdBasic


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

variable {V W Z P H J : X → Prop}

theorem pm_sum_sub (i : ∀ x, U x → W x) (j : ∀ y, V y → Z y) :
    ∀ x, mc_sum Q e f U V x → mc_sum Q e f W Z x := by
  intro x hx
  refine ⟨hx.1,fun b up => hx.2 b ⟨up.1,?_⟩⟩
  rintro z ⟨a,c,ua,vc,ac⟩
  exact up.2 z ⟨a,c,i a ua,j c vc,ac⟩

theorem pm_sum_congr (i : ∀ x, U x ↔ W x) (j : ∀ y, V y ↔ Z y) (x : X) :
    mc_sum Q e f U V x ↔ mc_sum Q e f W Z x :=
  ⟨pm_sum_sub (fun a => (i a).mp) (fun b => (j b).mp) x,
    pm_sum_sub (fun a => (i a).mpr) (fun b => (j b).mpr) x⟩

/-- Any additive inverse undoes the corresponding translation. -/
theorem pm_unshift (s : Start Q e f o) (p : mc_state Q e f P)
    (u : mc_state Q e f U) (v : mc_state Q e f V)
    (inv : ∀ z, mc_sum Q e f P U z ↔ mc_point Q e f o z) (x : X) :
    mc_sum Q e f P (mc_sum Q e f U V) x ↔ V x :=
  (mc_sum_assoc s p u v).symm.trans
    ((pm_sum_congr inv (fun _ => Iff.rfl) x).trans (mc_sum_zero_left s v))

/-- Inclusion makes the difference nonnegative because the smaller
    cut plus its reflection already contains zero. -/
theorem pm_shift (h : rf_law Q e o) (s : Start Q e f o) (bd : hr_bounded Q e f)
    (u : mc_pos Q e f o U) (v : mc_pos Q e f o V) (i : ∀ x, V x → U x) :
    ∃ A, mc_pos Q e f o A ∧ ∀ x, mc_sum Q e f V A x ↔ U x := by
  have neg := mc_neg_state s v.1
  have zero := (mc_sum_inv_left h s bd v.1 (x:=o)).mpr
    (norm_refl s.1.spine (adjoint_zero s.1.spine).1)
  exact ⟨_,⟨mc_sum_state s neg u.1,pm_sum_sub (fun _ t => t) i o zero⟩,
    pm_unshift s v.1 neg u.1 (fun _ => mc_sum_inv h s bd v.1)⟩

theorem pm_sum_cancel (h : rf_law Q e o) (s : Start Q e f o) (bd : hr_bounded Q e f)
    (u : mc_pos Q e f o U) (v : mc_pos Q e f o V) (w : mc_pos Q e f o W)
    (eq : ∀ x, mc_sum Q e f U V x ↔ mc_sum Q e f U W x) : ∀ x, V x ↔ W x := by
  have neg := mc_neg_state s u.1
  have inv (z : X) := mc_sum_inv_left h s bd u.1 (x:=z)
  intro x
  exact (pm_unshift s neg u.1 v.1 inv x).symm.trans
    ((pm_sum_congr (fun _ => Iff.rfl) eq x).trans (pm_unshift s neg u.1 w.1 inv x))

theorem pm_sum_real (s : Start Q e f o) (ru : mc_real Q e f U) (rv : mc_real Q e f V)
    (eq : ∀ x, mc_sum Q e f U V x ↔ W x) : mc_real Q e f W := by
  obtain ⟨a,fa,ua⟩ := ru
  obtain ⟨b,fb,vb⟩ := rv
  have p := s.1.spine
  obtain ⟨c,ab⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin fa.1 fb.1
  exact ⟨c,fa.add p fb ab ab,fun x => (eq x).symm.trans
    ((pm_sum_congr ua vb x).trans (mc_sum_point s fa fb ab))⟩

/-- Translation by an actual scalar preserves and reflects principal
    cuts. Its opposite is an actual scalar too, so no boundedness
    premise on the unit marks enters this argument. -/
theorem pm_shift_real (s : Start Q e f o) (u : mc_pos Q e f o U) (v : mc_pos Q e f o V)
    (ru : mc_real Q e f U) (eq : ∀ x, mc_sum Q e f U V x ↔ W x) :
    mc_real Q e f W ↔ mc_real Q e f V := by
  refine ⟨?_,fun rv => pm_sum_real s ru rv eq⟩
  intro rw
  obtain ⟨a,fa,ua⟩ := ru
  obtain ⟨b,fb,ab⟩ := cx_mirror s.1.spine fa
  have ba := (Seed.moves s.1.spine.incidence s.1.spine.moves).commute s.1.spine.origin ab
  have inv (z : X) : mc_sum Q e f (mc_point Q e f b) U z ↔ mc_point Q e f o z :=
    (pm_sum_congr (fun _ => Iff.rfl) ua z).trans (mc_sum_point s fb fa ba)
  have rb : mc_real Q e f (mc_point Q e f b) := ⟨b,fb,fun _ => Iff.rfl⟩
  apply pm_sum_real s rb rw
  intro x
  exact (pm_sum_congr (fun _ => Iff.rfl) (fun y => (eq y).symm) x).trans
    (pm_unshift s (mc_principal s fb) u.1 v.1 inv x)

#print axioms pm_sum_sub
#print axioms pm_sum_congr
#print axioms pm_unshift
#print axioms pm_shift
#print axioms pm_sum_cancel
#print axioms pm_sum_real
#print axioms pm_shift_real
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
