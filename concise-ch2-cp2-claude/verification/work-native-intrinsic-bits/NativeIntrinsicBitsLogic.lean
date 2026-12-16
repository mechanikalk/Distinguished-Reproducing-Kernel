import NativeIntrinsicBitsRead

/-! Unmarked truth, modus ponens and the exact logical cost of assigning every proposition a bit. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times Corner Grid)
open PencilMoves (zero_axis)

variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i x y q s t u v a b r z w k n j l d : X}
variable {M N D T S : X → X → Prop}

variable {P R : Prop}

def VerifiedBit (K : X → X → X → Prop) (P : Prop) :=
  ∃ x, ReadsBit K P x ∧ AtUnit K x

def BitCoverage (K : X → X → X → Prop) := ∀ P : Prop, ∃ x, ReadsBit K P x

theorem OrbitSource.verified (s : OrbitSource K e f o) (P : Prop) :
    VerifiedBit K P ↔ P :=
  ⟨fun ⟨_,v,u⟩ => v.2.mpr u,fun h =>
    ⟨e,(s.read_bit P e).mpr ((s.bits.one P).mpr h),(s.unit_only e).mpr rfl⟩⟩

theorem OrbitSource.coverage_iff (s : OrbitSource K e f o) :
    BitCoverage K ↔ ∀ P : Prop, P ∨ ¬ P :=
  ⟨fun a P => (s.readable P).mp (a P),fun a P => (s.readable P).mpr (a P)⟩

theorem bit_self (a : AtBit K x) : ReadsBit K (AtUnit K x) x := ⟨a,Iff.rfl⟩

theorem OrbitSource.table_laws (s : OrbitSource K e f o) (a : AtBit K x) (b : AtBit K y) (z : X) :
    (TableConjunction K x y z ↔ AtBit K z ∧ (AtUnit K z ↔ AtUnit K x ∧ AtUnit K y)) ∧
    (TableDisjunction K x y z ↔ AtBit K z ∧ (AtUnit K z ↔ AtUnit K x ∨ AtUnit K y)) ∧
    (TableImplication K x y z ↔ AtBit K z ∧ (AtUnit K z ↔ (AtUnit K x → AtUnit K y))) ∧
    (TableNegation K x z ↔ AtBit K z ∧ (AtUnit K z ↔ ¬ AtUnit K x)) := by
  have flip' (A : Prop) : ReadsBit K A z ↔ AtBit K z ∧ (AtUnit K z ↔ A) :=
    and_congr Iff.rfl ⟨Iff.symm,Iff.symm⟩
  have v := s.read_binary (bit_self a) (bit_self b) z
  exact ⟨v.1.trans (flip' _),v.2.trans (flip' _),
    (s.read_implication (bit_self a) (bit_self b) z).trans (flip' _),
    (s.read_negation (bit_self a) z).trans (flip' _)⟩

theorem OrbitSource.modus_ponens (s : OrbitSource K e f o)
    (a : AtUnit K x) (b : AtBit K y) (r : TableImplication K x y z) (c : AtUnit K z) :
    AtUnit K y :=
  ((s.table_laws (.inr a) b z).2.2.1.mp r).2.mp c a

theorem OrbitSource.proof_step (s : OrbitSource K e f o)
    (p : ReadsBit K P x) (q : ReadsBit K R y)
    (a : AtUnit K x) (r : TableImplication K x y z) (c : AtUnit K z) : R :=
  ((s.read_implication p q z).mp r).2.mpr c (p.2.mpr a)

theorem OrbitSource.represented_iff (s : OrbitSource K e f o)
    (p : ReadsBit K P x) (q : ReadsBit K R y) : (P ↔ R) ↔ x=y :=
  ⟨fun h => s.unique_bit (p.convert h) q,by
    rintro rfl
    exact p.2.trans q.2.symm⟩

#print axioms VerifiedBit
#print axioms BitCoverage
#print axioms OrbitSource.verified
#print axioms OrbitSource.coverage_iff
#print axioms bit_self
#print axioms OrbitSource.table_laws
#print axioms OrbitSource.modus_ponens
#print axioms OrbitSource.proof_step
#print axioms OrbitSource.represented_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
