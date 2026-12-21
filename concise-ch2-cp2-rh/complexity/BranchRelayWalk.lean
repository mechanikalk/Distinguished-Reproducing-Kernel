import BranchRelayTwo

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

/-- Starting at a contact, the final rows of each walk cover exactly
    the indicated level. Two final rows agree precisely when their tables agree. -/
theorem branch_relay_walk (w : rw_marked Q e o f M D P) (ee : Q e e)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e)
    (turn : ∃ I, SameViews Q I ∧ ∀ i j, ReadThrough Q I I i j ↔ Links K i j) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let gate := fun i j => Q i j ∨ Links K i j
    let twin := fun (U : X → X → Prop) i j => U i j ∨ ReadThrough Q U (Links K) i j
    let represents := fun A B => (blank A ∧ blank B) ∨ ∃ U, root A U ∧ equal B (twin U)
    let atGate := fun A i j => ∃ B : X → X → Prop, represents A B ∧ B i j
    let gateMatch := fun (B : X → X → Prop) i j z => (∀ k, B i k ↔ gate z k) ∧ B z j
    let gateStep := fun i j z => ∃ A B, represents A B ∧ gateMatch B i j z
    let gateWalk := fun h (W : X → X → X → Prop) =>
      ∀ P : X → (X → X → X → Prop) → Prop,
        (∀ k, SameRow Q k o → P k (fun i _ z => SameRow gate i z)) →
        (∀ k l (D : X → X → X → Prop), rc_count Q e o k → IntrinsicSum Q k e l → P k D →
          P l (fun i j z => ∃ x, gateStep i j x ∧ D x j z)) → P h W
    let endRows := fun d R (W : X → X → X → Prop) i j =>
      (∀ z, W i j z → ∃ A, level d R A ∧ atGate A z j) ∧
      (∀ A, level d R A → ∃ z, W i j z ∧ atGate A z j) ∧
      ∀ A U x y, W i j x → W i j y → atGate A x j → atGate U y j →
        (equal A U ↔ SameRow gate x y)
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d → ∀ W, gateWalk n W →
      ∀ R i j, atGate R i j → endRows d R W i j := by
  intro equal move stage level blank root gate twin represents atGate
  intro gateMatch gateStep gateWalk endRows
  intro t n d two power W path
  have axis := an_sum_axis w am_unit am_unit two
  have pin (A U : X → X → Prop) (x y j : X) (ax : atGate A x j)
      (uy : atGate U y j) (same : SameRow gate x y) : equal A U :=
    ((branch_relay_cell w ee face sq miss turn A x j ax).2 U).mp
      (((branch_relay_rows w ee face x y same j).1 U).mpr uy)
  let law := fun k (D : X → X → X → Prop) =>
    (∀ x y, SameRow gate x y → ∀ j z, D x j z ↔ D y j z) ∧
    ∀ m, rpow_at Q e o t k m → ∀ R i j, atGate R i j → endRows m R D i j
  suffices all : law n W from all.2 d power
  refine path law ?_ ?_
  · intro k ko
    constructor
    · intro x y same j z
      exact ⟨fun xz => am_trans (am_rev same) xz,fun yz => am_trans same yz⟩
    intro m size R i j atR
    obtain ⟨r,read⟩ := branch_relay_cell w ee face sq miss turn R i j atR
    have leaf := branch_leaf_row w ee m ((rpow_zero_iff w axis ko).mp size) R r
    refine ⟨?_,?_,?_⟩
    · intro z iz
      exact ⟨R,(leaf R).mpr (fun _ _ => Iff.rfl),
        ((branch_relay_rows w ee face i z iz j).1 R).mp atR⟩
    · intro A a
      exact ⟨i,am_refl,(read A).mpr ((leaf A).mp a)⟩
    intro A U x y ix iy ax uy
    exact ⟨fun _ => am_trans (am_rev ix) iy,pin A U x y j ax uy⟩
  intro k l D hk step prev
  constructor
  · intro x y same j z
    have rows := (branch_relay_rows w ee face x y same j).2
    constructor
    · rintro ⟨u,go,rest⟩
      exact ⟨u,(rows u).mp go,rest⟩
    rintro ⟨u,go,rest⟩
    exact ⟨u,(rows u).mpr go,rest⟩
  intro m size R i j atR
  obtain ⟨b,_,prior,_⟩ := rpow_total w axis hk
  have twice := ad_right w (an_group w) two am_one_left am_one_left
    ((rpow_step w prior step).mp size)
  have front := branch_front w ee (branch_power_cancel w two prior).1 twice R
    (branch_relay_cell w ee face sq miss turn R i j atR).1
  obtain ⟨down,up,compare⟩ := branch_relay_step w ee face sq miss turn R i j atR
  have follow := prev.2 b prior
  refine ⟨?_,?_,?_⟩
  · rintro z ⟨x,go,rest⟩
    obtain ⟨S,s,sx⟩ := down x go
    obtain ⟨A,a,az⟩ := (follow S x j sx).1 z rest
    exact ⟨A,(front A).mpr ⟨S,s,a⟩,az⟩
  · intro A a
    obtain ⟨S,s,sa⟩ := (front A).mp a
    obtain ⟨x,go,sx⟩ := up S s
    obtain ⟨z,rest,az⟩ := (follow S x j sx).2.1 A sa
    exact ⟨z,⟨x,go,rest⟩,az⟩
  rintro A U x y ⟨z,go,zx⟩ ⟨v,other,vy⟩ ax uy
  refine ⟨?_,pin A U x y j ax uy⟩
  intro eq
  obtain ⟨S,_,sz⟩ := down z go
  obtain ⟨T,_,tv⟩ := down v other
  obtain ⟨B,sb,bx⟩ := (follow S z j sz).1 x zx
  obtain ⟨C,tc,cy⟩ := (follow T v j tv).1 y vy
  have ba := ((branch_relay_cell w ee face sq miss turn B x j bx).2 A).mp ax
  have uc := ((branch_relay_cell w ee face sq miss turn U y j uy).2 C).mp cy
  have st := (branch_leaf w ee).2 b S T B C sb tc
    (fun a c => (ba a c).trans ((eq a c).trans (uc a c)))
  have zv := (compare S T z v go other sz tv).mp st
  have zy := (prev.1 z v zv j y).mpr vy
  exact ((follow S z j sz).2.2 A U x y zx zy ax uy).mp eq

#print axioms branch_relay_walk
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
