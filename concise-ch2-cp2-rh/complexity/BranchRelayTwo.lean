import BranchRelayStep

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q M D P R S T : X → X → Prop}
variable {K L : X → X → X → Prop} {e o f a b c d n t u v x y z : X}

variable {A B U V W : X → X → Prop} {i j k m : X}
variable {F G H : (X → X → Prop) → Prop} {l p q h : X}
variable {Y Z C E : X → X → Prop}

/-- Each occupied cell admits exactly two intermediate rows up to
    row agreement. For every represented input the corresponding two
    entries are mutually exclusive and their union gives the square. -/
theorem branch_relay_two (w : rw_marked Q e o f M D P) (ee : Q e e)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e)
    (turn : ∃ I, SameViews Q I ∧ ∀ i j, ReadThrough Q I I i j ↔ Links K i j) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let gate := fun i j => Q i j ∨ Links K i j
    let twin := fun (U : X → X → Prop) i j => U i j ∨ ReadThrough Q U (Links K) i j
    let represents := fun A B => (blank A ∧ blank B) ∨ ∃ U, root A U ∧ equal B (twin U)
    let atGate := fun A i j => ∃ B : X → X → Prop, represents A B ∧ B i j
    let gateMatch := fun (B : X → X → Prop) i j z => (∀ k, B i k ↔ gate z k) ∧ B z j
    let gateStep := fun i j z => ∃ A B, represents A B ∧ gateMatch B i j z
    ∀ R i j, atGate R i j → ∃ x y, gateStep i j x ∧ gateStep i j y ∧
      ¬ SameRow gate x y ∧ (∀ z, gateStep i j z ↔ SameRow gate x z ∨ SameRow gate y z) ∧
      ∀ A B, represents A B → (ReadThrough gate B B i j ↔ B x j ∨ B y j) ∧
        (B x j → ¬ B y j) := by
  intro equal blank root gate twin represents atGate gateMatch gateStep
  intro R i j hr
  have r := (branch_relay_cell w ee face sq miss turn R i j hr).1
  obtain ⟨lift,up,_⟩ := branch_orientation w ee face turn
  have first := up R r
  let T := ReadThrough Q (lift R) (Links K)
  obtain ⟨other,diff⟩ := branch_exchange w ee face sq miss (lift R) first.1
  have second : root R T := ⟨other.1,fun a b => (other.2 a b).trans (first.2 a b)⟩
  obtain ⟨back,forward,compare⟩ := branch_relay_step w ee face sq miss turn R i j hr
  obtain ⟨x,sx,hx⟩ := forward (lift R) first
  obtain ⟨y,sy,hy⟩ := forward T second
  have apart : ¬ SameRow gate x y :=
    fun same => diff ((compare (lift R) T x y sx sy hx hy).mpr same)
  have cover (z : X) : gateStep i j z ↔ SameRow gate x z ∨ SameRow gate y z := by
    constructor
    · intro sz
      obtain ⟨U,u,hz⟩ := back z sz
      rcases branch_cover w ee R (lift R) T r first second diff U u with a|b
      · exact .inl ((compare (lift R) U x z sx sz hx hz).mp a)
      exact .inr ((compare T U y z sy sz hy hz).mp b)
    rintro (xz|yz)
    · exact (branch_relay_shift w ee face x z xz i j).2.mp sx
    exact (branch_relay_shift w ee face y z yz i j).2.mp sy
  refine ⟨x,y,sx,sy,apart,cover,?_⟩
  intro A B rep
  have left := branch_relay_test w ee face sq miss turn i j x sx A B rep
  have right := branch_relay_test w ee face sq miss turn i j y sy A B rep
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro ⟨z,row,hit⟩
    have sz : gateStep i j z := ⟨A,B,rep,row,hit⟩
    rcases (cover z).mp sz with xz|yz
    · exact .inl (((branch_relay_shift w ee face x z xz i j).1 A B rep).mpr hit)
    exact .inr (((branch_relay_shift w ee face y z yz i j).1 A B rep).mpr hit)
  · rintro (a|b)
    · exact ⟨x,(left.mpr a).1,a⟩
    exact ⟨y,(right.mpr b).1,b⟩
  intro a b
  exact apart (fun k => ((left.mpr a).1 k).symm.trans ((right.mpr b).1 k))

#print axioms branch_relay_two
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
