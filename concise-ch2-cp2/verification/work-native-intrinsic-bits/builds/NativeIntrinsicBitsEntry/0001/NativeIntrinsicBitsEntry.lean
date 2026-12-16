import NativeIntrinsicBitsLogic

/-! Recover geometric arithmetic and point logic in the same chart. The readback of a proved proposition still depends on its proof. -/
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

def PointLogic (K : X → X → X → Prop) :=
  (∀ P : Prop, VerifiedBit K P ↔ P) ∧
  (∀ P : Prop, (∃ x, ReadsBit K P x) ↔ P ∨ ¬ P) ∧
  (BitCoverage K ↔ ∀ P : Prop, P ∨ ¬ P) ∧
  (∀ x y z, AtUnit K x → AtBit K y → TableImplication K x y z → AtUnit K z → AtUnit K y) ∧
  ∀ (P R : Prop) (x y : X), ReadsBit K P x → ReadsBit K R y →
    ((P ↔ R) ↔ x=y) ∧ ∀ z, (TableNegation K x z ↔ ReadsBit K (¬ P) z) ∧
    (TableConjunction K x y z ↔ ReadsBit K (P ∧ R) z) ∧
    (TableDisjunction K x y z ↔ ReadsBit K (P ∨ R) z) ∧
    (TableImplication K x y z ↔ ReadsBit K (P → R) z)

def IntrinsicChart (K : X → X → X → Prop) (e f o : X) :=
  let Q := Links K
  DirectMeasurements Q e f o ∧ DirectOperations Q e f ∧
    (∀ x y, SymmetryInverse K e x y ↔ StripInverse Q e f x y) ∧
    StripTruth Q e f o ∧ BitAlgebra Q e f ∧
    (∀ x, AtBit K x ↔ StripBit Q e f x) ∧ (∀ x, AtUnit K x ↔ x=e) ∧ PointLogic K

theorem OrbitSource.point_logic (s : OrbitSource K e f o) : PointLogic K := by
  refine ⟨s.verified,s.readable,s.coverage_iff,fun _ _ _ => s.modus_ponens,?_⟩
  intro P R x y p q
  exact ⟨s.represented_iff p q,fun z =>
    ⟨s.read_negation p z,(s.read_binary p q z).1,(s.read_binary p q z).2,s.read_implication p q z⟩⟩

theorem OrbitSource.intrinsic_chart (s : OrbitSource K e f o) : IntrinsicChart K e f o := by
  have p := s.site.2.2
  have h := s.chart_operations.1
  exact ⟨s.chart_measurements,s.chart_operations,fun x y =>
    (s.chart_inverse_product x y).trans ((axis_product p s.site.1.2.2.1 x y e).trans
      (h.inverse x y).symm),s.bits,strip_algebra s.bits p h,s.bit_only,s.unit_only,s.point_logic⟩

theorem intrinsic_recovery (p : ProbeFrame K e f o) (sep : OrbitSeparated K e)
    (thin : Thin (Links K)) (g : PathEquation K e f o (K e e)) :
    IntrinsicChart K e f o :=
  OrbitSource.intrinsic_chart ⟨p,sep,thin,K e e,g⟩

theorem OrbitSource.readback (s : OrbitSource K e f o) :
    VerifiedBit K (OrbitSource K e f o) ∧ VerifiedBit K (IntrinsicChart K e f o) ∧
    VerifiedBit K (∀ P : Prop, VerifiedBit K P ↔ P) ∧
    VerifiedBit K (∀ x y z, AtUnit K x → AtBit K y → TableImplication K x y z →
      AtUnit K z → AtUnit K y) :=
  ⟨(s.verified _).mpr s,(s.verified _).mpr s.intrinsic_chart,(s.verified _).mpr s.verified,
    (s.verified _).mpr (fun _ _ _ => s.modus_ponens)⟩

#print axioms PointLogic
#print axioms IntrinsicChart
#print axioms OrbitSource.point_logic
#print axioms OrbitSource.intrinsic_chart
#print axioms intrinsic_recovery
#print axioms OrbitSource.readback
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
