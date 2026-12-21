import BranchFootShared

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

/-- Each individual parent test is fixed at the blank by one raw
    cell. No full row or later stage is required. -/
theorem branch_foot_input (w : rw_marked Q e o f M D P) (ee : Q e e)
    (back : ∀ i j, Q i j ↔ Links L i j)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e)
    (turn : ∃ I, SameViews Q I ∧ ∀ i j, ReadThrough Q I I i j ↔ Links K i j) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → (F U ↔ G U)
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let off := fun _ : X → X → Prop => ¬ Q e e
    let contact := fun (U V : X → X → Prop) => ∃ i j, U i j ∧ V i j
    let appears := fun d R (F : (X → X → Prop) → Prop) T =>
      named T ∧ ∀ A, level d R A → (F A ↔ contact A T)
    let oneSource := fun d R F => binary d R F ∧ ∃ T, appears d R F T
    let raw := fun d R (F : (X → X → Prop) → Prop) i j => ∃ A, level d R A ∧ F A ∧ A i j
    let respectsMarks := fun d R (B : ((X → X → Prop) → Prop) → Prop) =>
      (∀ F, oneSource d R F → B F ∨ ¬ B F) ∧
      ∀ F G, oneSource d R F → oneSource d R G → sameOn d R F G → (B F ↔ B G)
    let twin := fun (U : X → X → Prop) i j => U i j ∨ ReadThrough Q U (Links K) i j
    let represents := fun A B => (blank A ∧ blank B) ∨ ∃ U, root A U ∧ equal B (twin U)
    let siblings := fun (F : (X → X → Prop) → Prop) U => F (ReadThrough Q U U)
    let bothChildren := fun m R F => raw m R (siblings F)
    let atGate := fun A i j => ∃ B : X → X → Prop, represents A B ∧ B i j
    let rawSlots := fun k (H : X → X → X → Prop) =>
      (∀ u, rc_count Q e o u → ro_less Q e o u k → ∃ x y, H u x y) ∧
      ∀ u v x y z l, H u x y → H v z l → SameRow Q u v →
        ∀ A, atGate A x y → atGate A z l
    let rawHit := fun k (H : X → X → X → Prop) (B : X → X → Prop) =>
      ∃ u x y, rc_count Q e o u ∧ ro_less Q e o u k ∧ H u x y ∧ B x y
    let nearBlank := fun d R b P => respectsMarks d R P ∧
      ∃ m H, IntrinsicSum Q d d m ∧ rawSlots b H ∧
        ∀ F, oneSource d R F → ¬ rawHit b H (bothChildren m R F) → (P off ↔ P F)
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R → ∀ A, level d R A → nearBlank d R e (fun F => F A) := by
  intro equal move stage level stable binary sameOn blank named root
  intro off contact appears oneSource raw respectsMarks twin represents siblings bothChildren
  intro atGate rawSlots rawHit nearBlank
  intro t n d two power R r A a
  obtain ⟨m,dbl⟩ := (an_group w).reversible.toProbeSum.total d d
  obtain ⟨y,_,hit⟩ := branch_relay_active w ee face turn A (branch_last Q e o d R A a)
  let H := fun (_ x z : X) => ∀ U, atGate U x z ↔ atGate U e y
  refine ⟨⟨fun _ f => f.1.2 A a,fun _ _ _ _ same => same A a⟩,m,H,⟨dbl,⟨?_,?_⟩,?_⟩⟩
  · exact fun _ _ _ => ⟨e,y,fun _ => Iff.rfl⟩
  · exact fun _ _ _ _ _ _ p q _ U h => (q U).mpr ((p U).mp h)
  intro F f no
  refine ⟨fun p => (p ee).elim,?_⟩
  intro yes
  have rep := branch_twin_input w ee back face sq miss turn t n d two power R r m dbl F f
  have law := branch_sparse_native w ee back face sq miss turn t n d two power R r F f.1
  have eq := law.2.2.2 A a yes (law.1.mpr f.2)
  have occurs := ((branch_relay_cell w ee face sq miss turn A e y hit).2 (raw d R F)).mpr
    (fun x z => (eq x z).symm)
  have p := (branch_relay_literal w ee face sq miss turn _ _ rep e y).2.mpr occurs
  exact (no ⟨o,e,y,rc_null am_refl,(ro_pos_iff w).mp (ro_unit w),fun _ => Iff.rfl,p⟩).elim

#print axioms branch_foot_input
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
