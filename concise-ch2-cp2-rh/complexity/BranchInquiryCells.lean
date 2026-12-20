import BranchInquiryRows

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

/-- The two incoming tables together provide every mark,
    and each individual cell depends on just one parent throughout
    the domain. -/
theorem branch_inquiry_cells (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let off := fun _ : X → X → Prop => ¬ Q e e
    let point := fun A => fun V => equal A V
    let basic := fun d R (C : ((X → X → Prop) → Prop) → Prop) =>
      C off ∧ ∀ A, level d R A → C (point A)
    let localCells := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, C F → ∀ i j, ∃ A, level d R A ∧
        ∀ G, C G → (F A ↔ G A) → (W F i j ↔ W G i j)
    let takes := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      localCells d R C W ∧ ∀ F, C F → named (W F)
    let productAt := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W Y : ((X → X → Prop) → Prop) → X → X → Prop) i j =>
      ∀ F, C F → (ReadThrough Q (W F) (Y F) i j ↔ finds d R F)
    let readsParents := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (J : (((X → X → Prop) → Prop) → Prop) → Prop) =>
      (∀ B, J B → (∀ F, C F → B F ∨ ¬ B F) ∧ ∃ A, level d R A ∧
        ∀ F G, C F → C G → (F A ↔ G A) → (B F ↔ B G)) ∧
      ∀ A, level d R A → ∃ B, J B ∧ ∀ F, C F → (B F ↔ F A)
    let cellTests := fun (W Y : ((X → X → Prop) → Prop) → X → X → Prop)
        (B : ((X → X → Prop) → Prop) → Prop) =>
      ∃ u v, (∀ F, B F ↔ W F u v) ∨ (∀ F, B F ↔ Y F u v)
    ∀ d R C W Y, basic d R C → (∀ F, C F → binary d R F) →
      takes d R C W → takes d R C Y → ∀ i j, productAt d R C W Y i j →
        readsParents d R C (cellTests W Y) := by
  intro equal move stage level stable binary finds blank named off
  intro point basic localCells takes productAt readsParents cellTests
  intro d R C W Y base inputs left right i j verdict
  have control := branch_trace_control w ee d R C W Y base inputs left right i j verdict
  have classify (B : ((X → X → Prop) → Prop) → Prop) (cell : cellTests W Y B) :
      (∀ F, C F → B F ∨ ¬ B F) ∧ ∃ A, level d R A ∧
        ∀ F G, C F → C G → (F A ↔ G A) → (B F ↔ B G) := by
    obtain ⟨u,v,side⟩ := cell
    have read (Z : ((X → X → Prop) → Prop) → X → X → Prop) (ok : takes d R C Z)
        (pin : ∀ F A, C F → level d R A → F A → equal (Z (point A)) (Z F))
        (entry : ∀ F, B F ↔ Z F u v) :
        (∀ F, C F → B F ∨ ¬ B F) ∧ ∃ A, level d R A ∧
          ∀ F G, C F → C G → (F A ↔ G A) → (B F ↔ B G) := by
      constructor
      · intro F f
        rcases (branch_trace_definite w ee d R C Z
          (fun _ leaf _ _ => leaf Z ok) F f).2 u v with hit|no
        · exact .inl ((entry F).mpr hit)
        exact .inr (fun h => no ((entry F).mp h))
      obtain ⟨A,a,localRead⟩ := ok.1 off base.1 u v
      refine ⟨A,a,?_⟩
      intro F G f g same
      refine (entry F).trans (Iff.trans ?_ (entry G).symm)
      rcases (inputs F f).2 A a with yes|no
      · exact (pin F A f a yes u v).symm.trans (pin G A g a (same.mp yes) u v)
      exact (localRead F f ⟨fun p => (p ee).elim,fun p => (no p).elim⟩).symm.trans
        (localRead G g ⟨fun p => (p ee).elim,fun p => (no (same.mpr p)).elim⟩)
    rcases side with l|r
    · exact read W left (fun F A f a x => (control F A f a x).1) l
    exact read Y right (fun F A f a x => (control F A f a x).2) r
  refine ⟨classify,?_⟩
  intro A a
  have ca := base.2 A a
  have single : finds d R (point A) := ⟨A,a,fun _ _ => Iff.rfl⟩
  obtain ⟨k,z,p,q,step⟩ := branch_product_contact w ee _ _ (left.2 _ ca) (right.2 _ ca)
    i j ((verdict _ ca).mpr single)
  have literal (B : ((X → X → Prop) → Prop) → Prop) (cell : cellTests W Y B)
      (hit : B (point A)) (no : ¬ B off) : ∀ F, C F → (B F ↔ F A) := by
    obtain ⟨U,u,same⟩ := (classify B cell).2
    have au : equal A U := by
      refine ((inputs _ ca).2 U u).resolve_right ?_
      intro ne
      exact no ((same _ _ ca base.1 ⟨fun p => (ne p).elim,fun p => (p ee).elim⟩).mp hit)
    intro F f
    refine Iff.trans ?_ ((inputs F f).1 A U au).symm
    constructor
    · intro h
      refine ((inputs F f).2 U u).resolve_right ?_
      intro absent
      exact no ((same F off f base.1 ⟨fun p => (absent p).elim,fun p => (p ee).elim⟩).mp h)
    intro yes
    exact (same _ F ca f ⟨fun _ => yes,fun _ => au⟩).mp hit
  have l : cellTests W Y (fun F => W F i k) := ⟨i,k,.inl (fun _ => Iff.rfl)⟩
  have r : cellTests W Y (fun F => Y F z j) := ⟨z,j,.inr (fun _ => Iff.rfl)⟩
  rcases (classify _ l).1 off base.1 with hit|no
  · refine ⟨_,r,literal _ r q ?_⟩
    intro other
    obtain ⟨_,_,bad⟩ := (verdict off base.1).mp (step _ _ (left.2 _ base.1) hit other)
    exact bad ee
  exact ⟨_,l,literal _ l p no⟩

#print axioms branch_inquiry_cells
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
