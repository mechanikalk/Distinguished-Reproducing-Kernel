import UnitFamily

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

/-- A normalized mark is precisely a mark supporting the two tables. -/
theorem un_support : rw_at Q x ↔ ∃ K L, rax_solution Q x K L := by
  constructor
  · rintro ⟨_,_,_,_,_,w⟩
    exact ⟨_,_,rax_solution_iff.mpr (au_build w)⟩
  rintro ⟨_,_,s⟩
  obtain ⟨_,_,_,_,_,w,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  exact ⟨_,_,_,_,_,w⟩

/-- It suffices to start anywhere live. The initial reference can be
    forgotten. The resulting unit class is intrinsic to Q. -/
theorem un_marks (h : unscaled Q) :
    ∀ x, (un_at Q x ↔ ∃ y, Q x y) ∧
      ((∃ K L, rax_solution Q x K L) ↔
        Q x x ∨ ∃ n u, (∀ t, ¬ Q u t) ∧ shiftBy Q x n u ∧ Q n x) := by
  obtain ⟨_,_,_,_,_,_,w⟩ := rw_literal.mp (un_rows h)
  exact fun _ => ⟨un_free w,un_support.symm.trans (un_recognize h)⟩

/-- Normalize using the incoming contact. Recover both readings on Q
    and its decoded copy, then register the unit classification and
    uniqueness statement along arbitrary finite chains. -/
theorem un_return (h : unscaled Q) :
    let R := tl_missing (translateAll Q)
    ∃ e o i n K L, rax_solution Q e K L ∧ Concise.ContactInput.readings Q e K L ∧
      Concise.ContactInput.readings R e K L ∧
      IntrinsicSum Q e n o ∧ am_mul Q e o i i n ∧
      pz_description Q e o i K L ∧ pz_description R e o i K L ∧
      ∀ T, pure_chain K L
        (unscaled Q ∧ rows Q ∧ Equivalent Q R ∧ unscaled R ∧
          (∀ x, (un_at Q x ↔ ∃ y, Q x y) ∧
            (rw_at Q x ↔ ap_value Q e o x x e) ∧
            (ro_positive Q e o x → (rw_at Q x ↔ SameRow Q x e))) ∧
          (∀ a U V, rax_solution Q a U V →
            ∃ H, Bridge Q Q H ∧ H e a ∧
              ∀ x y z b c d, H x b → H y c → H z d →
                (K x y z ↔ U b c d) ∧ (L x y z ↔ V b c d)) ∧
          ∀ Z W, pure_chain K L Z W → (W ↔ Z)) T → T := by
  obtain ⟨_,_,_,_,_,_,base⟩ := un_literal.mp h
  obtain ⟨e,_,_,_,_,_,_,_,_,_,_,_,w⟩ := un_select base
  obtain ⟨n,en,_⟩ := (an_group w).inverse e
  obtain ⟨i,_,_,_,ii,_⟩ := an_quarter w en
  have raw := un_rows h
  obtain ⟨d,again,_⟩ := tl_repeat raw
  have r := tl_pair w
  have b := tl_again w d r
  have s := au_build w
  have t := rax_solution_iff.mpr s
  exact ⟨_,_,i,n,_,_,t,r,b,en,ii,pz_build w en ii r,
    pz_build (au_marked d w) ((d.sum _ _ _).mp en) (au_mul d ii) b,
    au_register _ ⟨h,raw,d,un_weaken again,fun _ => ⟨un_free w,un_mark_norm w,un_positive w⟩,
      fun _ _ _ => un_unique t,fun _ _ => au_chain_iff s⟩ X Q e _ _ s⟩

#print axioms un_support
#print axioms un_marks
#print axioms un_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
