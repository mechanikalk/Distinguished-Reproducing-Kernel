import BranchSparseBlock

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

/-- If the singleton outputs distinguish their parents, omitting one
    parent leaves every input sparse. A blank output on the empty input
    permits at most one blank singleton, which the root rule selects. -/
theorem branch_sparse_omit (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let off := fun _ : X → X → Prop => ¬ Q e e
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let point := fun A => fun V => equal A V
    let sparse := fun d R (F : (X → X → Prop) → Prop) =>
      ∀ A B, level d R A → level d R B → F A → F B → equal A B
    let basic := fun d R (C : ((X → X → Prop) → Prop) → Prop) =>
      C off ∧ ∀ A, level d R A → C (point A)
    let localCells := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, C F → ∀ i j, ∃ A, level d R A ∧
        ∀ G, C G → (F A ↔ G A) → (W F i j ↔ W G i j)
    let separatesPoints := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ A B, level d R A → level d R B → equal (W (point A)) (W (point B)) → equal A B
    let skip := fun A (F : (X → X → Prop) → Prop) U => F U ∧ ¬ equal A U
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R → ∀ C W, basic d R C → (∀ F, C F → binary d R F) →
        (∀ F, C F → named (W F)) → localCells d R C W → separatesPoints d R W →
        ∃ A, level d R A ∧ ∀ F, C F → sparse d R (skip A F) := by
  intro equal move stage level stable binary off blank named point sparse basic localCells
  intro separatesPoints skip t n d two power R r C W base inputs form cells sep
  have control (G : (X → X → Prop) → Prop) (g : C G) (v : SameViews Q (W G)) :
      ∃ U, level d R U ∧ ∀ H, C H → (G U ↔ H U) → equal (W G) (W H) := by
    obtain ⟨⟨j,hit⟩,pin⟩ := branch_identify w ee v
    obtain ⟨U,u,read⟩ := cells G g e j
    refine ⟨U,u,?_⟩
    intro H h same
    have entry := (read H h same).mp hit
    rcases form H h with live|empty
    · exact (pin e j hit _ live).mp entry
    exact (empty e j entry).elim
  rcases form off base.1 with live|empty
  · obtain ⟨U,u,read⟩ := control off base.1 live
    have keep (A : X → X → Prop) (a : level d R A) (apart : ¬ equal U A) :
        equal (W off) (W (point A)) :=
      read _ (base.2 A a) ⟨fun h => (h ee).elim,
        fun h => (apart (fun i j => (h i j).symm)).elim⟩
    refine ⟨U,u,?_⟩
    intro F _ A B a b x y
    exact sep A B a b (fun i j => (keep A a x.2 i j).symm.trans (keep B b y.2 i j))
  let silent := fun A => level d R A ∧ blank (W (point A))
  have moveBlank (A B : X → X → Prop) (eq : equal A B) (h : silent A) : silent B := by
    have b := branch_change Q e o d R A B h.1 eq
    refine ⟨b,?_⟩
    intro i j hit
    obtain ⟨U,_,read⟩ := cells _ (base.2 A h.1) i j
    have same : point A U ↔ point B U := ⟨fun p x y => (eq x y).symm.trans (p x y),
      fun p x y => (eq x y).trans (p x y)⟩
    exact h.2 i j ((read _ (base.2 B b) same).mpr hit)
  have test : binary d R silent := by
    refine ⟨fun A B eq => ⟨moveBlank A B eq,moveBlank B A (fun i j => (eq i j).symm)⟩,?_⟩
    intro A a
    rcases form _ (base.2 A a) with v|no
    · obtain ⟨j,hit⟩ := (branch_identify w ee v).1
      exact .inr (fun h => h.2 e j hit)
    exact .inl ⟨a,no⟩
  obtain ⟨pick,rule⟩ := branch_uniform_choice w ee back face sq miss turn t n d two power
  let U := pick R silent
  obtain ⟨u,found,_⟩ := rule R silent r test
  have active (A : X → X → Prop) (a : level d R A) (apart : ¬ equal U A) :
      SameViews Q (W (point A)) := by
    refine (form _ (base.2 A a)).resolve_right ?_
    intro no
    have gone : silent U := found.mpr ⟨A,a,a,no⟩
    exact apart (sep U A u a (fun i j =>
      ⟨fun p => (gone.2 i j p).elim,fun p => (no i j p).elim⟩))
  refine ⟨U,u,?_⟩
  intro F f
  have agrees (A : X → X → Prop) (a : level d R A) (hit : skip U F A) :
      equal (W (point A)) (W F) := by
    have v := active A a hit.2
    obtain ⟨B,b,read⟩ := control _ (base.2 A a) v
    rcases (branch_table_test w ee d R A a).2 B b with eq|no
    · exact read F f ⟨fun _ => ((inputs F f).1 A B eq).mp hit.1,fun _ => eq⟩
    have bad := read off base.1 ⟨fun h => (no h).elim,fun h => (h ee).elim⟩
    obtain ⟨j,p⟩ := (branch_identify w ee v).1
    exact (empty e j ((bad e j).mp p)).elim
  intro A B a b x y
  exact sep A B a b (fun i j => (agrees A a x i j).trans (agrees B b y i j).symm)

#print axioms branch_sparse_omit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
