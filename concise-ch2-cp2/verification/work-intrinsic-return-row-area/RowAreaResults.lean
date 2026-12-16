import RowAreaLiteral
import RowAreaJoint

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

/-- Existence of a pair of observation predicates and uniqueness at
    one mark. The proof uses neither a volume nor a power formula. -/
theorem rax_raw (h : Concise.ContactInput.rows Q) :
    ∃ e K L, Concise.ContactInput.observe Q e K L ∧
      ∀ U V, Concise.ContactInput.observe Q e U V →
        (∀ x y z, K x y z ↔ U x y z) ∧ (∀ x y z, L x y z ↔ V x y z) := by
  obtain ⟨e,o,f,M,D,P,w⟩ := rw_literal.mp h
  obtain ⟨K,L,p⟩ := rax_exists w
  exact ⟨e,K,L,(rax_literal w).mpr p,fun _ _ t => rax_rigid w p ((rax_literal w).mp t)⟩

theorem rax_again (w : rw_marked Q e o f M D P)
    (obs : Concise.ContactInput.observe Q e K L) (d : Equivalent Q N) :
    Concise.ContactInput.observe N e K L ∧
      ∀ U V, Concise.ContactInput.observe N e U V →
        (∀ x y z, K x y z ↔ U x y z) ∧ (∀ x y z, L x y z ↔ V x y z) := by
  have p := (rax_literal w).mp obs
  have fixed := rax_fixed_iff.mp (show rax_fixed Q e K L from ⟨⟨o,f,M,D,P,w⟩,p⟩)
  have newer := (rax_fixed_iff.mpr (au_transfer d fixed)).2
  have wt := au_marked d w
  exact ⟨(rax_literal wt).mpr newer,fun _ _ t => rax_rigid wt newer ((rax_literal wt).mp t)⟩

/-- At one admissible unit mark the raw rule is inhabited, all its
    cells have values and its two faces survive contact decoding.
    The exponents are allowed to be independent in the comparison. -/
theorem rax_readings (h : Concise.ContactInput.rows Q) :
    ∃ e o f M D P K L, rw_marked Q e o f M D P ∧
      Concise.ContactInput.observe Q e K L ∧
      (∀ x y, (∃ z, K x y z ∧ ∀ t, K x y t → SameRow Q t z) ∧
        (∃ z, L x y z ∧ ∀ t, L x y t → SameRow Q t z)) ∧
      (∀ U V, Concise.ContactInput.observe Q e U V ↔
        (∀ x y z, U x y z ↔ ac_compact Q e o x y z) ∧
        (∀ x y z, V x y z ↔ ac_partner Q e o x y z)) ∧
      (∀ i j, Concise.ContactInput.observe Q e (rgc_eval Q e o i) (rgc_partner Q e o j) ↔
        rd_terminal Q e o i ∧ rd_terminal Q e o j) ∧
      (∃ N, (N = Links K ∨ N = Links L) ∧ Equivalent Q N ∧
        Concise.ContactInput.observe N e K L ∧
        ∀ U V, Concise.ContactInput.observe N e U V →
          (∀ x y z, K x y z ↔ U x y z) ∧ (∀ x y z, L x y z ↔ V x y z)) ∧
      ¬ Concise.ContactInput.observe Q e (rgc_eval Q e o e) (rgc_partner Q e o e) := by
  obtain ⟨e,o,f,M,D,P,K,L,w,s,p,_,formula,_,no⟩ := rax_joint h
  have obs := (rax_literal w).mpr p
  refine ⟨e,o,f,M,D,P,K,L,w,obs,rax_cells s,
    fun _ _ => (rax_literal w).trans (formula _ _),
    fun _ _ => (rax_literal w).trans (rax_degree w),?_,fun t => no ((rax_literal w).mp t)⟩
  rcases s with ⟨d,_⟩|⟨d,_⟩
  · exact ⟨_,.inl rfl,d,rax_again w obs d⟩
  exact ⟨_,.inr rfl,d,rax_again w obs d⟩

#print axioms rax_raw
#print axioms rax_again
#print axioms rax_readings
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
