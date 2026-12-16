import SignedLiteralDual
import SignedStabilizers

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {R S T : X → X → Prop}

/-- Expansion of the standalone formula on arbitrary tables. This
    step needs neither validity nor a choice of representatives. -/
theorem hs_dual_formula :
    hs_dual K x y z ↔ ∃ i v t, hs_unit K i ∧ hs_half K x v ∧ K v y t ∧
      ((hs_half K t t ∧ hs_half K z z) ∨ ∃ H J, hs_guided K H J ∧ H i t ∧ H z i) := by
  let row := SameRow (KernelEdges K)
  let full (S : X → X → Prop) := (∀ a, ∃ b, S a b) ∧ (∀ b, ∃ a, S a b)
  let action (S : X → X → Prop) := full S ∧
    (∀ {a b c d}, row a c → row b d → S a b → S c d) ∧ KeepsLabels K S
  have act (S) : action S ↔ TableAction K S :=
    ⟨fun h => ⟨h.1.1,h.1.2,h.2.1,h.2.2⟩,fun h => ⟨⟨h.total,h.onto⟩,h.respects,h.compares⟩⟩
  let quarter (R : X → X → Prop) := action R ∧
    (∀ S, action S → ∀ {a b c d}, S a c → S b d → (R a b ↔ R c d)) ∧
    PeriodFour (KernelEdges K) R
  have turn (R) : quarter R ↔ TableSelected K R :=
    ⟨fun h => ⟨(act R).mp h.1,fun S g => h.2.1 S ((act S).mpr g),h.2.2⟩,
      fun h => ⟨(act R).mpr h.1,fun S g => h.2.1 S ((act S).mp g),h.2.2⟩⟩
  let half (a b : X) := ∃ R, quarter R ∧ Chain R R a b
  have neg (a b) : half a b ↔ hs_half K a b :=
    ⟨fun ⟨R,h,g⟩ => ⟨R,(turn R).mp h,g⟩,fun ⟨R,h,g⟩ => ⟨R,(turn R).mpr h,g⟩⟩
  let along (a b : X) := half a a ∨ ∀ S, action S → S a a → S b b
  have line (a b) : along a b ↔ (hs_half K a a ∨ ∀ S, TableAction K S → S a a → S b b) :=
    ⟨fun h => h.imp (neg a a).mp (fun t S g => t S ((act S).mpr g)),
     fun h => h.imp (neg a a).mpr (fun t S g => t S ((act S).mp g))⟩
  let motion (H : X → X → Prop) :=
    full H ∧ ∀ {a b}, H a b → ∀ i, along i a ↔ along i b
  let hit (a b : X) := ∃ v, half v v ∧ K a b v
  have cell (a b) : hit a b ↔ ∃ v, hs_half K v v ∧ K a b v :=
    ⟨fun ⟨v,h,g⟩ => ⟨v,(neg v v).mp h,g⟩,fun ⟨v,h,g⟩ => ⟨v,(neg v v).mpr h,g⟩⟩
  let coupled (H J : X → X → Prop) :=
    motion H ∧ motion J ∧ ∀ {a b c d}, H a c → J b d → hit a b → hit c d
  have pair (H J) : coupled H J ↔ hs_guided K H J := by
    constructor
    · rintro ⟨⟨⟨a,b⟩,c⟩,⟨⟨d,e⟩,f⟩,g⟩
      exact ⟨⟨a,b,fun t i => (line i _).symm.trans ((c t i).trans (line i _))⟩,
        ⟨d,e,fun t i => (line i _).symm.trans ((f t i).trans (line i _))⟩,
        fun t u h => (cell _ _).mp (g t u ((cell _ _).mpr h))⟩
    rintro ⟨⟨a,b,c⟩,⟨d,e,f⟩,g⟩
    exact ⟨⟨⟨a,b⟩,fun t i => (line i _).trans ((c t i).trans (line i _).symm)⟩,
      ⟨⟨d,e⟩,fun t i => (line i _).trans ((f t i).trans (line i _).symm)⟩,
      fun t u h => (cell _ _).mpr (g t u ((cell _ _).mp h))⟩
  change (∃ i v t, hs_unit K i ∧ half x v ∧ K v y t ∧
    ((half t t ∧ half z z) ∨ ∃ H J, coupled H J ∧ H i t ∧ H z i)) ↔ _
  constructor
  · rintro ⟨i,v,t,m,h,k,g⟩
    refine ⟨i,v,t,m,(neg x v).mp h,k,?_⟩
    rcases g with ⟨p,q⟩|⟨H,J,p,a,b⟩
    · exact .inl ⟨(neg t t).mp p,(neg z z).mp q⟩
    exact .inr ⟨H,J,(pair H J).mp p,a,b⟩
  rintro ⟨i,v,t,m,h,k,g⟩
  refine ⟨i,v,t,m,(neg x v).mpr h,k,?_⟩
  rcases g with ⟨p,q⟩|⟨H,J,p,a,b⟩
  · exact .inl ⟨(neg t t).mpr p,(neg z z).mpr q⟩
  exact .inr ⟨H,J,(pair H J).mpr p,a,b⟩

#print axioms hs_dual_formula
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
