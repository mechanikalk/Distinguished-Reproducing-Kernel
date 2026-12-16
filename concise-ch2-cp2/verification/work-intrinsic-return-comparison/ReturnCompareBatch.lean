import ReturnCompareRadius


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

/-- An answer is above all lower requests and below all upper requests. -/
def rv_answer (K : X → X → X → Prop) (U V : X → Prop) (x : X) :=
  rv_top K U x ∧ ∀ y, V y → Range.Precedes K x y

def rv_finite (K : X → X → X → Prop) (U V : X → Prop) :=
  ∀ A B, Batch A → Batch B → (∀ x, A x → U x) → (∀ x, B x → V x) →
    ∃ z, rv_answer K A B z

def rv_fill (K : X → X → X → Prop) :=
  ∀ U V, (∃ v, V v) → rv_finite K U V → ∃ z, rv_answer K U V z

/-- The origin answers an empty batch. Each insertion retains the
    previous maximum or replaces it with the inserted point. -/
theorem rv_batch_reply (h : rf_law (Links K) e o) (s : Start (Links K) e f o)
    (r : ReturnsAt K e f o) (batch : Batch U) : rv_reply K U := by
  obtain ⟨A,fin,eq⟩ := batch
  have ans : rv_reply K A := by
    refine fin (rv_reply K) ?_ ?_
    · exact ⟨o,fun y => ⟨fun _ _ bad => bad.elim,
        fun _ => (Range.least r).mpr s.1.spine.origin y⟩⟩
    rintro S x ⟨z,top⟩
    rcases rv_total h s r x z with xz|zx
    · refine ⟨z,fun b => ⟨?_,fun ub => (top b).mpr (fun y sy => ub y (.inl sy))⟩⟩
      rintro zb y (sy|rfl)
      · exact (top b).mp zb y sy
      exact Range.chain r xz zb
    refine ⟨x,fun b => ⟨?_,fun ub => ub x (.inr rfl)⟩⟩
    rintro xb y (sy|rfl)
    · exact (top b).mp (Range.chain r zx xb) y sy
    exact xb
  obtain ⟨z,top⟩ := ans
  exact ⟨z,fun b => (top b).trans ⟨fun ub y uy => ub y ((eq y).mp uy),
    fun ub y ay => ub y ((eq y).mpr ay)⟩⟩

/-- Singleton batches test each lower against each upper. Conversely
    the maximum of any finite lower batch meets every compatible upper. -/
theorem rv_finite_iff (h : rf_law (Links K) e o) (s : Start (Links K) e f o)
    (r : ReturnsAt K e f o) {V : X → Prop} :
    rv_finite K U V ↔ ∀ b, V b → rv_top K U b := by
  constructor
  · intro test b vb x ux
    obtain ⟨z,low,high⟩ := test _ _ (Release.single x) (Release.single b)
      (fun _ eq => eq.symm ▸ ux) (fun _ eq => eq.symm ▸ vb)
    exact Range.chain r (low x rfl) (high b rfl)
  intro pair A B fa _ subA subB
  obtain ⟨z,top⟩ := rv_batch_reply h s r fa
  exact ⟨z,(top z).mp (Range.reflexive r z),fun b hb =>
    (top b).mpr (fun x ax => pair b (subB b hb) x (subA x ax))⟩

/-- Taking every upper bound as an upper request makes an answer
    represent the common upper comparisons of the entire lower family. -/
theorem rv_fill_iff (h : rf_law (Links K) e o) (s : Start (Links K) e f o)
    (r : ReturnsAt K e f o) : rv_fill K ↔ rv_closed K := by
  constructor
  · intro fill A bound
    obtain ⟨z,low,high⟩ := fill A (rv_top K A) bound
      ((rv_finite_iff h s r).mpr (fun _ ub => ub))
    exact ⟨z,fun b => ⟨fun zb x ax => Range.chain r (low x ax) zb,high b⟩⟩
  rintro closed A B ⟨b,hb⟩ fin
  have pair := (rv_finite_iff h s r).mp fin
  obtain ⟨z,top⟩ := closed A ⟨b,pair b hb⟩
  exact ⟨z,(top z).mp (Range.reflexive r z),fun y by' => (top y).mpr (pair y by')⟩

#print axioms rv_answer
#print axioms rv_finite
#print axioms rv_fill
#print axioms rv_batch_reply
#print axioms rv_finite_iff
#print axioms rv_fill_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
