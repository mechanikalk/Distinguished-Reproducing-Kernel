import ReturnRowSolution
import ReturnPureRecords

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
theorem rw_record_tables (sol : rw_solution Q e K L) :
    pure_record_ready K e ∧ pure_record_ready L e := by
  obtain ⟨Y,W,G,E,O,C,b,d,h,a,u,v⟩ := sol
  obtain ⟨F,s⟩ := ev_forward (rf_forward h).1
  have left : ∀ x, ∃ y, G x y := b.elim (fun h => h.left) (fun h => h.left)
  have right : ∀ y, ∃ x, G x y := b.elim (fun h => h.right) (fun h => h.right)
  have z := s.1.spine.origin
  have live := pure_record_live s a
  have diag := pure_record_total s a E E
  exact ⟨pure_record_carry (O := O) left right d u (fun _ _ =>
    ⟨(pure_record_zero s a (.inl z)).1,(pure_record_zero s a (.inr z)).1⟩) live.1 diag.1,
    pure_record_carry (O := O) left right d v (fun _ _ =>
    ⟨(pure_record_zero s a (.inl z)).2,(pure_record_zero s a (.inr z)).2⟩) live.2 diag.2⟩

section
variable {Z W : Prop}

theorem rw_chain_iff (sol : rw_solution Q e K L) (c : pure_chain K L Z W) : W ↔ Z := by
  obtain ⟨k,l⟩ := rw_record_tables sol
  exact ⟨pure_chain_read c,c (fun T => Z → T) id
    (fun _ f p => pure_record_write k (f p)) (fun _ f p => pure_record_write l (f p))⟩

theorem rw_register (Z : Prop) (proof : Z) :
    ∀ (Y : Type) (G : Y → Y → Prop) (E : Y) (U V : Y → Y → Y → Prop),
      rw_solution G E U V → ∀ T, pure_chain U V Z T → T :=
  fun _ _ _ _ _ sol _ c => (rw_chain_iff sol c).mpr proof

/-- Every endpoint is readable and may be recorded on either face. -/
theorem rw_chain_extend (sol : rw_solution Q e K L) (c : pure_chain K L Z W) :
    (W ↔ Z) ∧
    (pure_chain K L Z (pure_record K W) ∧ (pure_record K W ↔ Z)) ∧
    (pure_chain K L Z (pure_record L W) ∧ (pure_record L W ↔ Z)) :=
  ⟨rw_chain_iff sol c,⟨(pure_chain_next c).1,rw_chain_iff sol (pure_chain_next c).1⟩,
    ⟨(pure_chain_next c).2,rw_chain_iff sol (pure_chain_next c).2⟩⟩

/-- The entire recovery rule can itself be recorded to arbitrary depth. -/
theorem rw_chain_return (sol : rw_solution Q e K L) :
    ∀ T, pure_chain K L
      (∀ (Y : Type) (G : Y → Y → Prop) (E : Y) (U V : Y → Y → Y → Prop),
        rw_solution G E U V → ∀ Z W, pure_chain U V Z W → (W ↔ Z)) T → T :=
  rw_register _ (fun _ _ _ _ _ h _ _ c => rw_chain_iff h c) X Q e K L sol


theorem rw_both (s : rw_solution Q e K L) :
    pure_record K (pure_record L Z) ↔ Z :=
  ⟨fun r => pure_record_read (pure_record_read r),fun z =>
    pure_record_write (rw_record_tables s).1 (pure_record_write (rw_record_tables s).2 z)⟩

theorem rw_strength :
    (∃ e K L, rw_solution Q e K L ∧ pure_record K (pure_record L Z)) ↔
      (Concise.ContactInput.rows Q ∧ rw_indexed Q) ∧ Z := by
  constructor
  · rintro ⟨e,K,L,s,r⟩
    exact ⟨rw_answer_iff.mp ⟨e,K,L,s⟩,(rw_both s).mp r⟩
  rintro ⟨h,z⟩
  obtain ⟨e,K,L,s⟩ := rw_answer_iff.mpr h
  exact ⟨e,K,L,s,(rw_both s).mpr z⟩

end

#print axioms rw_record_tables
#print axioms rw_chain_iff
#print axioms rw_register
#print axioms rw_chain_extend
#print axioms rw_chain_return
#print axioms rw_both
#print axioms rw_strength
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
