import TransportExtension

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

variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
variable {L : X → X → X → Prop}

variable {p q r s n g : X}

open Concise.ContactInput

/-- A family of simultaneous matched comparisons with one common base.
    The same base relation supplies every additional coordinate. -/
def tg_state (Q : X → X → Prop) {I : Type} (x : X) (v : I → X) (k : X) (l : I → X) :=
  Q x k ∧ ∀ i, matched Q (v i) k x (l i)

def tg_extend {I : Type} (d : X) (v : I → X) (i : Option I) : X :=
  match i with
  | none => d
  | some j => v j

theorem tg_old (w : rw_marked Q e o f M D P) {I : Type} (v l : I → X) (x k : X) :
    tg_state Q x (tg_extend o v) k (tg_extend o l) ↔ tg_state Q x v k l := by
  refine ⟨fun h => ⟨h.1,fun i => h.2 (some i)⟩,?_⟩
  intro h
  refine ⟨h.1,?_⟩
  intro i
  cases i with
  | none => exact tg_neutral w x k
  | some i => exact h.2 i

/-- The new pair contacts. Every earlier row fails at the same new
    column, including the earlier row with exactly the same base. -/
theorem tg_new (w : rw_marked Q e o f M D P) (xk : Q x k) (I : Type) :
    tg_state Q x (tg_extend x (fun _ : I => o)) k (tg_extend k (fun _ : I => o)) ∧
    ∀ y (v : I → X), ¬ tg_state Q y (tg_extend o v) k (tg_extend k (fun _ : I => o)) := by
  constructor
  · refine ⟨xk,?_⟩
    intro i
    cases i with
    | none =>
      obtain ⟨a,p,_⟩ := ap_total w x k
      exact tl_match.mpr ((tf_equal w p p).mpr am_refl)
    | some i => exact tg_neutral w x k
  intro y v p
  have m : tf_match Q o k y k := tl_match.mp (p.2 none)
  have refl := pmv_of (sc_refl Q)
  exact ra_origin w k ((m _ _ refl k k rfl rfl).mpr p.1)

theorem tg_grow (h : rows Q) :
    ∃ o x k, Origin Q o ∧ Q x k ∧ ∀ I : Type,
      (∀ a b (v l : I → X), tg_state Q a (tg_extend o v) b (tg_extend o l) ↔ tg_state Q a v b l) ∧
      tg_state Q x (tg_extend x (fun _ : I => o)) k (tg_extend k (fun _ : I => o)) ∧
      ∀ y (v : I → X), ¬ tg_state Q y (tg_extend o v) k (tg_extend k (fun _ : I => o)) := by
  obtain ⟨e,o,f,M,D,P,w⟩ := rw_literal.mp h
  obtain ⟨k,ek⟩ := (ag_classify w e).resolve_left
    (fun z => am_one_live w ((am_is_zero w).mp z))
  exact ⟨o,e,k,ra_origin w,ek,fun I =>
    ⟨fun a b v l => tg_old w v l a b,tg_new w ek I⟩⟩

theorem tg_family (w : rw_marked Q e o f M D P) {I : Type} (d v : I → X)
    (xu : translateAll Q b x u) (t : ∀ i, variation Q b x (v i) (d i))
    (kb : shiftBy Q k b j) (l : I → X) :
    tg_state Q x d k l ↔ tg_state Q u v j l := by
  have g (i : I) := (tg_iff w).mpr ⟨xu,fun _ => t i⟩ k j (l i) kb
  exact ⟨fun p => ⟨(xu _ _ kb).mp p.1,fun i => ((g i).mp ⟨p.1,p.2 i⟩).2⟩,
    fun p => ⟨(xu _ _ kb).mpr p.1,fun i => ((g i).mpr ⟨p.1,p.2 i⟩).2⟩⟩

#print axioms tg_state
#print axioms tg_extend
#print axioms tg_old
#print axioms tg_new
#print axioms tg_grow
#print axioms tg_family
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
