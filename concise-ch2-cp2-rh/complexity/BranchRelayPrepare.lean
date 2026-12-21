import BranchRelayPair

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

/-- A fixed orientation prepares the two possible intermediate rows
    from the target cell. It never inspects the table to be squared.
    Any other orientation gives the same set of joint rows. -/
theorem branch_relay_prepare (w : rw_marked Q e o f M D P) (ee : Q e e)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e)
    (turn : ∃ I, SameViews Q I ∧ ∀ i j, ReadThrough Q I I i j ↔ Links K i j) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let orients := fun (lift : ((X → X → Prop) → X → X → Prop)) =>
      (∀ A, SameViews Q A → root A (lift A)) ∧
      ∀ A B, SameViews Q A → SameViews Q B → (equal (lift A) (lift B) ↔ equal A B)
    let gate := fun i j => Q i j ∨ Links K i j
    let twin := fun (U : X → X → Prop) i j => U i j ∨ ReadThrough Q U (Links K) i j
    let represents := fun A B => (blank A ∧ blank B) ∨ ∃ U, root A U ∧ equal B (twin U)
    let gateMatch := fun (B : X → X → Prop) i j z => (∀ k, B i k ↔ gate z k) ∧ B z j
    let gateStep := fun i j z => ∃ A B, represents A B ∧ gateMatch B i j z
    ∃ lift, orients lift ∧ ∀ f, orients f → ∀ i j,
      ((∀ A B, represents A B → ¬ B i j) ∧ ∀ z, ¬ gateStep i j z) ∨
      ∃ U, SameViews Q U ∧ U i j ∧ (∀ V, SameViews Q V → (V i j ↔ equal U V)) ∧
        ∃ x y, move (f U) i x ∧ move (f (ReadThrough Q U (Links K))) i y ∧
          ¬ SameRow gate x y ∧ (∀ z, gateStep i j z ↔ SameRow gate x z ∨ SameRow gate y z) ∧
          ∀ A B, represents A B → (ReadThrough gate B B i j ↔ B x j ∨ B y j) ∧ (B x j → ¬ B y j) := by
  intro equal move blank root orients gate twin represents gateMatch gateStep
  let atGate := fun A i j => ∃ B : X → X → Prop, represents A B ∧ B i j
  obtain ⟨lift,up,faith⟩ := branch_orientation w ee face turn
  refine ⟨lift,⟨up,faith⟩,?_⟩
  intro f orient i j
  obtain ⟨_,_,no|yes⟩ := branch_cell w ee i j
  · have silent (A B : X → X → Prop) (rep : represents A B) : ¬ B i j := by
      intro hit
      obtain ⟨U,u,p⟩ := (((branch_twin_members w ee face sq miss turn A B).mp rep).2 i j).mp hit
      exact no.2 _ u.1 p
    refine .inl ⟨silent,?_⟩
    rintro z ⟨A,B,rep,row,p⟩
    exact silent _ _ (branch_twin_multiply w ee face _ _ _ _ rep rep) ⟨z,row,p⟩
  obtain ⟨_,_,U,_,u,hit,_,pin,_⟩ := yes
  let R := ReadThrough Q U U
  let V := ReadThrough Q U (Links K)
  have a : root R U := ⟨u,fun _ _ => Iff.rfl⟩
  have here : atGate R i j := ⟨twin U,.inr ⟨U,a,fun _ _ => Iff.rfl⟩,.inl hit⟩
  obtain ⟨b,diff⟩ := branch_exchange w ee face sq miss U u
  have left := orient.1 U u
  have right := orient.1 V b.1
  obtain ⟨x,ix⟩ := views_row (views_reverse left.1) i
  obtain ⟨y,iy⟩ := views_row (views_reverse right.1) i
  have get := branch_relay_root w ee face sq miss turn R i j here
  obtain ⟨sx,hx⟩ := get U _ a left x ix
  obtain ⟨sy,hy⟩ := get V _ b right y iy
  have apart : ¬ SameRow gate x y := fun same => diff
    (((branch_relay_step w ee face sq miss turn R i j here).2.2 U V x y sx sy hx hy).mpr same)
  exact .inr ⟨U,u,hit,pin,x,y,ix,iy,apart,
    branch_relay_pair w ee face sq miss turn i j x y sx sy apart⟩

#print axioms branch_relay_prepare
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
