import RowAreaRigidity
import ReturnArithmeticRegister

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

/-- The same mark is retained in the contact presentation and the
    comparison. Neither evaluated table is specified by a formula. -/
def rax_fixed (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop) :=
  (∃ o f M D P, rw_marked Q e o f M D P) ∧ rax_observe Q e K L

def rax_solution (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop) :=
  (Equivalent Q (Links K) ∧ rax_fixed (Links K) e K L) ∨
  (Equivalent Q (Links L) ∧ rax_fixed (Links L) e K L)

theorem rax_fixed_iff : rax_fixed Q e K L ↔ au_fixed Q e K L := by
  constructor
  · rintro ⟨⟨o,f,M,D,P,w⟩,obs⟩
    exact ⟨o,f,M,D,P,w,(rax_formula w).mp obs⟩
  rintro ⟨o,f,M,D,P,w,k,l⟩
  exact ⟨⟨o,f,M,D,P,w⟩,(rax_formula w).mpr ⟨k,l⟩⟩

theorem rax_solution_iff : rax_solution Q e K L ↔ au_solution Q e K L := by
  constructor
  · rintro (⟨d,h⟩|⟨d,h⟩)
    · exact .inl ⟨d,rax_fixed_iff.mp h⟩
    exact .inr ⟨d,rax_fixed_iff.mp h⟩
  rintro (⟨d,h⟩|⟨d,h⟩)
  · exact .inl ⟨d,rax_fixed_iff.mpr h⟩
  exact .inr ⟨d,rax_fixed_iff.mpr h⟩

theorem rax_recover : rax_solution Q e K L ↔ rax_fixed Q e K L :=
  rax_solution_iff.trans (au_criterion.trans rax_fixed_iff.symm)

theorem rax_input : Concise.ContactInput.rows Q ↔ ∃ e K L, rax_solution Q e K L := by
  constructor
  · intro h
    obtain ⟨e,o,f,M,D,P,w⟩ := rw_literal.mp h
    obtain ⟨K,L,p⟩ := rax_exists w
    exact ⟨e,K,L,rax_recover.mpr ⟨⟨o,f,M,D,P,w⟩,p⟩⟩
  rintro ⟨e,K,L,p⟩
  obtain ⟨o,f,M,D,P,w⟩ := (rax_recover.mp p).1
  exact rw_literal.mpr ⟨e,o,f,M,D,P,w⟩

theorem rax_cells (s : rax_solution Q e K L) (x y : X) :
    (∃ z, K x y z ∧ ∀ t, K x y t → SameRow Q t z) ∧
    (∃ z, L x y z ∧ ∀ t, L x y t → SameRow Q t z) := by
  obtain ⟨o,f,M,D,P,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
  obtain ⟨⟨a,p,g⟩,⟨b,t,r⟩⟩ := ac_total w x y
  exact ⟨⟨a,(k x y a).mpr p,fun u m => g u ((k x y u).mp m)⟩,
    ⟨b,(l x y b).mpr t,fun u m => r u ((l x y u).mp m)⟩⟩

/-- With one and the same unit mark, admissible outputs agree over all
    witnesses of the condition on rows. -/
theorem rax_same_mark {U₀ V₀ : X → X → X → Prop}
    (s : rax_solution Q e K L) (t : rax_solution Q e U₀ V₀) :
    (∀ x y z, K x y z ↔ U₀ x y z) ∧ (∀ x y z, L x y z ↔ V₀ x y z) := by
  obtain ⟨⟨_,_,_,_,_,w⟩,p⟩ := rax_recover.mp s
  exact rax_rigid w p (rax_recover.mp t).2

/-- Every proved proposition can be recorded in the solution without
    changing its assumptions. -/
theorem rax_register (Z : Prop) (proof : Z) :
    ∀ (Y : Type) (G : Y → Y → Prop) (E : Y) (U V : Y → Y → Y → Prop),
      rax_solution G E U V → ∀ T, pure_chain U V Z T → T :=
  fun Y G E U V s => au_register Z proof Y G E U V (rax_solution_iff.mp s)

theorem rax_strength {Z : Prop} :
    (∃ e K L, rax_solution Q e K L ∧ pure_record K (pure_record L Z)) ↔
      Concise.ContactInput.rows Q ∧ Z := by
  refine ⟨?_,?_⟩
  · rintro ⟨e,K,L,s,r⟩
    exact ⟨rax_input.mpr ⟨e,K,L,s⟩,(au_both (rax_solution_iff.mp s)).mp r⟩
  rintro ⟨h,z⟩
  obtain ⟨e,K,L,s⟩ := rax_input.mp h
  exact ⟨e,K,L,s,(au_both (rax_solution_iff.mp s)).mpr z⟩

theorem rax_return (h : Concise.ContactInput.rows Q) :
    ∃ e K L, rax_solution Q e K L ∧ rax_observe Q e K L ∧
      (∀ x y, (∃ z, K x y z ∧ ∀ t, K x y t → SameRow Q t z) ∧
        (∃ z, L x y z ∧ ∀ t, L x y t → SameRow Q t z)) ∧
      (∀ U V, rax_solution Q e U V →
        (∀ x y z, K x y z ↔ U x y z) ∧ (∀ x y z, L x y z ↔ V x y z)) ∧
      ∀ T, pure_chain K L
        (Concise.ContactInput.rows Q ∧ rax_solution Q e K L ∧
          (Concise.ContactInput.rows Q ↔ ∃ a U V, rax_solution Q a U V) ∧
          (∀ Z W, pure_chain K L Z W → (W ↔ Z))) T → T := by
  obtain ⟨e,K,L,s⟩ := rax_input.mp h
  exact ⟨e,K,L,s,(rax_recover.mp s).2,rax_cells s,fun _ _ => rax_same_mark s,
    rax_register _ ⟨h,s,rax_input,fun _ _ => au_chain_iff (rax_solution_iff.mp s)⟩ X Q e K L s⟩

#print axioms rax_fixed
#print axioms rax_solution
#print axioms rax_fixed_iff
#print axioms rax_solution_iff
#print axioms rax_recover
#print axioms rax_input
#print axioms rax_cells
#print axioms rax_same_mark
#print axioms rax_register
#print axioms rax_strength
#print axioms rax_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
