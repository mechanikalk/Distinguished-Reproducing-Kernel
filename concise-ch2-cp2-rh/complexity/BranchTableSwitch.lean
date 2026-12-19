import BranchPairedUnit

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

/-- No answer to the eventual question is needed to choose the
    input. The two endpoint tables already suffice. In the paired
    case both can be live and the original unit query still works. -/
theorem branch_table_switch (w : rw_marked Q e o f M D P) (ee : Q e e)
    (back : ∀ i j, Q i j ↔ Links L i j)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let off := fun _ : X → X → Prop => ¬ Q e e
    let on := fun _ : X → X → Prop => Q e e
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let cells := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → ∀ i j, ∃ A, level d R A ∧
        ∀ G, binary d R G → (F A ↔ G A) → (W F i j ↔ W G i j)
    let supplied := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → named (W F)
    let choose := fun (p : Prop) (U V : X → X → Prop) i j => (p ∧ U i j) ∨ (¬ p ∧ V i j)
    let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
    let opposite := fun x y => ∃ a b c g,
      ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
      ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
      IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
    let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
    let paired := fun U => ReadThrough Q U (cross U)
    let viaPair := fun d R (B : ((X → X → Prop) → Prop) → Prop) =>
      ∃ W, cells d R W ∧ ∀ F, binary d R F →
        SameViews Q (W F) ∧ (cross (paired (W F)) e e ↔ B F)
    let viaGate := fun d R (B : ((X → X → Prop) → Prop) → Prop) =>
      ∃ A U V, level d R A ∧ SameViews Q U ∧ SameViews Q V ∧
        ∀ F, binary d R F →
          (query Q e e (choose (F A) U V) ↔ B F) ∧
          (cross (paired (choose (F A) U V)) e e ↔ B F)
    ∀ d R,
      (∀ W, supplied d R W → (cells d R W ↔
        ∃ A, level d R A ∧ ∀ F, binary d R F → equal (W F) (choose (F A) (W on) (W off)))) ∧
      ∀ B, (∀ F, binary d R F → B F ∨ ¬ B F) → (viaPair d R B ↔ viaGate d R B) := by
  intro equal move stage level stable binary off on blank named cells supplied choose query
  intro opposite cross paired viaPair viaGate d R
  have zero : binary d R off := ⟨fun _ _ _ => Iff.rfl,fun _ _ => .inr (fun h => h ee)⟩
  have one : binary d R on := ⟨fun _ _ _ => Iff.rfl,fun _ _ => .inl ee⟩
  have switch (W : ((X → X → Prop) → Prop) → X → X → Prop) (form : supplied d R W) :
      cells d R W ↔ ∃ A, level d R A ∧
        ∀ F, binary d R F → equal (W F) (choose (F A) (W on) (W off)) := by
    constructor
    · intro each
      obtain ⟨A,a,fixed⟩ := (branch_supplied_cells w ee d R W form).mp each
      refine ⟨A,a,?_⟩
      intro F f i j
      have rule := branch_gate X (F A) (F A) (W on) (W off) Q Q
      rcases f.2 A a with pos|neg
      · exact (fixed F on f one ⟨fun _ => ee,fun _ => pos⟩ i j).trans (rule.1 pos i j).symm
      exact (fixed F off f zero ⟨fun h => (neg h).elim,fun h => (h ee).elim⟩ i j).trans
        (rule.2.1 neg i j).symm
    rintro ⟨A,a,gate⟩ F f i j
    refine ⟨A,a,?_⟩
    intro G g same
    have eq := (branch_gate X (F A) (G A) (W on) (W off) (W on) (W off)).2.2 same
      (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
    exact (gate F f i j).trans ((eq i j).trans (gate G g i j).symm)
  refine ⟨switch,?_⟩
  intro B dec
  have law := (branch_paired_unit w ee back face sq miss d R B dec).2
  constructor
  · rintro ⟨W,each,run⟩
    obtain ⟨A,a,gate⟩ := (switch W (fun F f => .inl (run F f).1)).mp each
    refine ⟨A,W on,W off,a,(run on one).1,(run off zero).1,?_⟩
    intro F f
    have h := gate F f
    obtain ⟨v,hit⟩ := run F f
    have refl : equal Q Q := fun _ _ => Iff.rfl
    have read := branch_product_congr (Q:=Q) h (branch_product_congr (Q:=Q) refl h) e e
    have ok := read.symm.trans ((law _ v).2.2.symm.trans hit)
    exact ⟨ok,(law _ (views_congr v h)).2.2.trans ok⟩
  rintro ⟨A,U,V,a,u,v,run⟩
  refine ⟨fun F => choose (F A) U V,?_,?_⟩
  · intro F f i j
    refine ⟨A,a,?_⟩
    intro G g same
    exact (branch_gate X (F A) (G A) U V U V).2.2 same
      (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) i j
  intro F f
  refine ⟨?_,(run F f).2⟩
  have gate := branch_gate X (F A) (F A) U V Q Q
  rcases f.2 A a with yes|no
  · exact views_congr u (fun i j => (gate.1 yes i j).symm)
  exact views_congr v (fun i j => (gate.2.1 no i j).symm)

#print axioms branch_table_switch
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
