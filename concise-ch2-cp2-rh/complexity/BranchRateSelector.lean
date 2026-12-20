import BranchExecuteReturn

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

/-- One fixed root choice generates a selector for all recovered depths.
    At each depth the generated operations agree on every binary input,
    so taking their union introduces no additional table entries. -/
theorem branch_rate_selector (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    ∀ t, IntrinsicSum Q e e t →
      ∃ choose : X → (X → X → Prop) → ((X → X → Prop) → Prop) → X → X → Prop,
        ∀ n d, rpow_at Q e o t n d → rule d (choose n) := by
  intro equal move stage level stable binary finds sameOn rule t two
  obtain ⟨next,step⟩ := branch_root_choice w ee back face sq miss turn
  let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
  let lower := fun (F : (X → X → Prop) → Prop) R => ∃ U, root R U ∧ F U
  let start := fun (R : X → X → Prop) (_ : (X → X → Prop) → Prop) => R
  let grow := fun (pick : (X → X → Prop) → ((X → X → Prop) → Prop) → X → X → Prop) R F =>
    next (pick R (lower F)) F
  let generated := fun n (pick : (X → X → Prop) → ((X → X → Prop) → Prop) → X → X → Prop) =>
    ∀ C : X → ((X → X → Prop) → ((X → X → Prop) → Prop) → X → X → Prop) → Prop,
      (∀ i, SameRow Q i o → C i start) →
      (∀ i j P, rc_count Q e o i → IntrinsicSum Q i e j → C i P → C j (grow P)) →
      C n pick
  have base : ∀ i, SameRow Q i o → generated i start :=
    fun i z _ first _ => first i z
  have push : ∀ i j P, rc_count Q e o i → IntrinsicSum Q i e j →
      generated i P → generated j (grow P) :=
    fun i j P hi ij prev C first add => add i j P hi ij (prev C first add)
  let choose := fun n R F i j => ∃ P, generated n P ∧ P R F i j
  let uniqueAt := fun n d => ∃ pick, generated n pick ∧ rule d pick ∧
    ∀ l T, generated l T → SameRow Q n l →
      ∀ R F, SameViews Q R → binary d R F → equal (pick R F) (T R F)
  refine ⟨choose,?_⟩
  intro n d power
  have unique : uniqueAt n d := by
    refine rpow_induct power uniqueAt ?_ ?_
    · intro k h ko he
      refine ⟨start,base k ko,?_,?_⟩
      · intro R F r ok
        have law := branch_leaf_row w ee h he R r
        have v := (law R).mpr (fun _ _ => Iff.rfl)
        refine ⟨v,⟨fun p => ⟨_,v,p⟩,?_⟩,fun _ _ eq _ _ => eq⟩
        rintro ⟨A,a,p⟩
        exact (ok.1 _ _ ((law A).mp a)).mpr p
      intro l T gen same R F _ _
      refine gen (fun j P => SameRow Q k j → equal R (P R F)) ?_ ?_ same
      · exact fun _ _ _ _ _ => Iff.rfl
      intro i j _ hi ij _ kj
      exact (roc_live w hi ij (am_trans (am_rev kj) ko)).elim
    intro i k h m prior ih ik prod
    have hi := rpow_count prior
    have hd := (branch_power_cancel w two prior).1
    have dd := ad_right w (an_group w) two am_one_left am_one_left prod
    obtain ⟨pick,built,prev,only⟩ := ih
    refine ⟨grow pick,push i k pick hi ik built,?_,?_⟩
    · intro R F r ok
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
    intro l T gen same R F r ok
    obtain ⟨sub,_,child⟩ := step h m hd dd R F ok
    have name := (child _ (prev R _ r sub).1).2.2
    let compare := fun j P => generated j P ∧
      (SameRow Q k j → equal (grow pick R F) (P R F))
    suffices both : compare l T from both.2 same
    refine gen compare ?_ ?_
    · intro j jo
      exact ⟨base j jo,fun kj => (roc_live w hi ik (am_trans kj jo)).elim⟩
    intro j q P hj jq before
    refine ⟨push j q P hj jq before.1,?_⟩
    intro kq
    have agreed := only j P before.1 (rc_injective w ik jq kq) R _ r sub
    exact name (P R (lower F)) F agreed (fun _ _ => Iff.rfl)
  obtain ⟨pick,built,law,only⟩ := unique
  have agree : ∀ R F, SameViews Q R → binary d R F → equal (pick R F) (choose n R F) := by
    intro R F r ok i j
    refine ⟨fun p => ⟨pick,built,p⟩,?_⟩
    rintro ⟨T,gen,p⟩
    exact (only n T gen am_refl R F r ok i j).mpr p
  intro R F r ok
  obtain ⟨a,read,cmp⟩ := law R F r ok
  have eq := agree R F r ok
  refine ⟨branch_change Q e o d R _ _ a eq,(ok.1 _ _ eq).symm.trans read,?_⟩
  intro S G rs g same i j
  exact (eq i j).symm.trans ((cmp S G rs g same i j).trans (agree S G (views_congr r rs) g i j))

#print axioms branch_rate_selector
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
