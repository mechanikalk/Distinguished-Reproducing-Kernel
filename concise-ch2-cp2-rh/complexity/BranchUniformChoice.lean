import BranchNegativeForm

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

/-- A single rule for all parents and all definite predicates at a
    given depth. The induction carries an operation, so choosing a
    witness separately for each predicate is unnecessary. -/
theorem branch_uniform_choice (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → (F U ↔ G U)
    let rule := fun d (pick : (X → X → Prop) → ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ R F, SameViews Q R → binary d R F →
        level d R (pick R F) ∧ (F (pick R F) ↔ finds d R F) ∧
        ∀ S G, equal R S → binary d S G → sameOn d R F G → equal (pick R F) (pick S G)
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∃ pick, rule d pick := by
  intro equal move stage level stable binary finds sameOn rule t n d two power
  obtain ⟨next,step⟩ := branch_root_choice w ee back face sq miss turn
  let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
  let lower := fun (F : (X → X → Prop) → Prop) R => ∃ U, root R U ∧ F U
  refine rpow_induct power (fun _ m => ∃ pick, rule m pick) ?_ ?_
  · intro _ h _ he
    refine ⟨fun R _ => R,?_⟩
    intro R F r ok
    have law := branch_leaf_row w ee h he R r
    have v := (law R).mpr (fun _ _ => Iff.rfl)
    refine ⟨v,⟨fun p => ⟨_,v,p⟩,?_⟩,fun _ _ eq _ _ => eq⟩
    rintro ⟨A,a,p⟩
    exact (ok.1 _ _ ((law A).mp a)).mpr p
  intro j _ h m prior ih _ prod
  have hd := (branch_power_cancel w two prior).1
  have dd := ad_right w (an_group w) two am_one_left am_one_left prod
  obtain ⟨pick,prev⟩ := ih
  refine ⟨fun R F => next (pick R (lower F)) F,?_⟩
  intro R F r ok
  obtain ⟨sub,fwd,child⟩ := step h m hd dd R F ok
  obtain ⟨a,hit,cmp⟩ := prev R _ r sub
  obtain ⟨z,read,name⟩ := child _ a
  refine ⟨(branch_root_level w h m hd dd R _ _ z).mpr a,read.trans (hit.trans fwd),?_⟩
  intro S G eq g same
  refine name _ G ?_ same
  have transfer : sameOn h R (lower F) (lower G) := by
    intro A b
    constructor
    · rintro ⟨U,u,p⟩
      exact ⟨U,u,(same U ((branch_root_level w h m hd dd R _ _ u).mpr b)).mp p⟩
    rintro ⟨U,u,p⟩
    exact ⟨U,u,(same U ((branch_root_level w h m hd dd R _ _ u).mpr b)).mpr p⟩
  exact cmp S _ eq (step h m hd dd S G g).1 transfer

#print axioms branch_uniform_choice
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
