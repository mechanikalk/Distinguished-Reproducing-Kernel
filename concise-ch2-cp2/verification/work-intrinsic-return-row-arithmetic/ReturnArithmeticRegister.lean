import ReturnArithmeticTables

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
section
variable {Z W : Prop}

theorem au_chain_iff (sol : au_solution Q e K L) (c : pure_chain K L Z W) : W ↔ Z := by
  obtain ⟨k,l⟩ := au_ready sol
  exact ⟨pure_chain_read c,c (fun T => Z → T) id
    (fun _ f p => pure_record_write k (f p)) (fun _ f p => pure_record_write l (f p))⟩

theorem au_register (Z : Prop) (proof : Z) :
    ∀ (Y : Type) (G : Y → Y → Prop) (E : Y) (U V : Y → Y → Y → Prop),
      au_solution G E U V → ∀ T, pure_chain U V Z T → T :=
  fun _ _ _ _ _ sol _ c => (au_chain_iff sol c).mpr proof

/-- Every endpoint is readable and may be recorded on either face. -/
theorem au_chain_extend (sol : au_solution Q e K L) (c : pure_chain K L Z W) :
    (W ↔ Z) ∧
    (pure_chain K L Z (pure_record K W) ∧ (pure_record K W ↔ Z)) ∧
    (pure_chain K L Z (pure_record L W) ∧ (pure_record L W ↔ Z)) :=
  ⟨au_chain_iff sol c,⟨(pure_chain_next c).1,au_chain_iff sol (pure_chain_next c).1⟩,
    ⟨(pure_chain_next c).2,au_chain_iff sol (pure_chain_next c).2⟩⟩

/-- The entire recovery rule can itself be recorded to arbitrary depth. -/
theorem au_chain_return (sol : au_solution Q e K L) :
    ∀ T, pure_chain K L
      (∀ (Y : Type) (G : Y → Y → Prop) (E : Y) (U V : Y → Y → Y → Prop),
        au_solution G E U V → ∀ Z W, pure_chain U V Z W → (W ↔ Z)) T → T :=
  au_register _ (fun _ _ _ _ _ h _ _ c => au_chain_iff h c) X Q e K L sol


theorem au_both (s : au_solution Q e K L) :
    pure_record K (pure_record L Z) ↔ Z :=
  ⟨fun r => pure_record_read (pure_record_read r),fun z =>
    pure_record_write (au_ready s).1 (pure_record_write (au_ready s).2 z)⟩

theorem au_strength :
    (∃ e K L, au_solution Q e K L ∧ pure_record K (pure_record L Z)) ↔
      Concise.ContactInput.rows Q ∧ Z := by
  constructor
  · rintro ⟨e,K,L,s,r⟩
    exact ⟨au_iff.mpr ⟨e,K,L,s⟩,(au_both s).mp r⟩
  rintro ⟨h,z⟩
  obtain ⟨e,K,L,s⟩ := au_iff.mp h
  exact ⟨e,K,L,s,(au_both s).mpr z⟩

end

/-- The datum, its reconstruction criterion, and the rule for reading
    records can all be recorded at arbitrary finite depth. -/
theorem au_return (h : Concise.ContactInput.rows Q) :
    ∃ e K L, au_solution Q e K L ∧
      ∀ T, pure_chain K L
        (Concise.ContactInput.rows Q ∧
          (Concise.ContactInput.rows Q ↔ ∃ a U V, au_solution Q a U V) ∧
          au_fixed Q e K L ∧
          ∀ Z W, pure_chain K L Z W → (W ↔ Z)) T → T := by
  obtain ⟨e,K,L,s⟩ := au_iff.mp h
  exact ⟨e,K,L,s,au_register _ ⟨h,au_iff,au_criterion.mp s,fun _ _ => au_chain_iff s⟩ X Q e K L s⟩

#print axioms au_chain_iff
#print axioms au_register
#print axioms au_chain_extend
#print axioms au_chain_return
#print axioms au_both
#print axioms au_strength
#print axioms au_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
