import BranchSparseRead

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

/-- The lifted input has the supplied form exactly when it marks
    at most one parent. In that case crossing back gives every mark
    at its original contacts. A collision erases the whole reading. -/
theorem branch_sparse_form (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let opposite := fun x y => ∃ a b c g,
      ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
      ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
      IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
    let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
    let paired := fun U => ReadThrough Q U (cross U)
    let target := fun S i j u v =>
      ∃ x p, move S i x ∧ ap_value Q e o x j p ∧ ap_value Q e o u v p
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let orients := fun (lift : ((X → X → Prop) → X → X → Prop)) =>
      (∀ A, SameViews Q A → root A (lift A)) ∧
      ∀ A B, SameViews Q A → SameViews Q B → (equal (lift A) (lift B) ↔ equal A B)
    let stream := fun d R (lift : (X → X → Prop) → X → X → Prop)
        (F : (X → X → Prop) → Prop) i j => ∃ A, level d R A ∧ F A ∧ lift A i j
    let sparse := fun d R (F : (X → X → Prop) → Prop) =>
      ∀ A B, level d R A → level d R B → F A → F B → equal A B
    let unpack := fun (T : X → X → Prop) => cross (paired T)
    let raw := fun d R (F : (X → X → Prop) → Prop) i j => ∃ A, level d R A ∧ F A ∧ A i j
    let contact := fun (U V : X → X → Prop) => ∃ i j, U i j ∧ V i j
    let appears := fun d R (F : (X → X → Prop) → Prop) T =>
      named T ∧ ∀ A, level d R A → (F A ↔ contact A T)
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R → ∀ lift, orients lift → ∀ F, binary d R F →
        (named (stream d R lift F) ↔ sparse d R F) ∧
        (sparse d R F → equal (unpack (stream d R lift F)) (raw d R F) ∧
          appears d R F (unpack (stream d R lift F))) ∧
        (¬ sparse d R F → blank (paired (stream d R lift F))) ∧
        (∀ i j, unpack (stream d R lift F) i j ↔ sparse d R F ∧
          level d R (target Q i j) ∧ F (target Q i j)) := by
  intro equal move stage level stable binary opposite cross paired target
  intro blank named root orients stream sparse unpack raw contact appears
  intro t n d two power R r lift up F f
  have data := branch_sparse_native w ee back face sq miss turn t n d two power R r F f
  have via := branch_sparse_read w ee back face sq miss d R lift up F
  have live := branch_last Q e o d R
  have force (v : named (stream d R lift F)) : sparse d R F := by
    have pin (A : X → X → Prop) (a : level d R A) (x : F A) :
        equal (lift A) (stream d R lift F) := by
      have u := (up.1 A (live A a)).1
      obtain ⟨⟨j,h⟩,only⟩ := branch_identify w ee u
      have hit : stream d R lift F e j := ⟨A,a,x,h⟩
      exact (only e j h _ (v.resolve_right (fun no => no e j hit))).mp hit
    intro A B a b x y
    exact (up.2 A B (live A a) (live B b)).mp
      (fun i j => (pin A a x i j).trans (pin B b y i j).symm)
  refine ⟨⟨force,?_⟩,?_,?_,?_⟩
  · intro one
    obtain ⟨pick,rule⟩ := branch_uniform_choice w ee back face sq miss turn t n d two power
    obtain ⟨a,find,_⟩ := rule R F r f
    rcases f.2 _ a with x|no
    · have eq := (via.1 _ a x one).1
      exact .inl (views_congr (up.1 _ (live _ a)).1 (fun i j => (eq i j).symm))
    refine .inr ?_
    rintro i j ⟨A,v,y,_⟩
    exact no (find.mpr ⟨A,v,y⟩)
  · intro one
    have eq : equal (unpack (stream d R lift F)) (raw d R F) :=
      fun i j => (via.2 i j).trans ⟨fun p => p.2,fun p => ⟨one,p⟩⟩
    obtain ⟨form,hit⟩ := data.2.1.mp one
    refine ⟨eq,?_,?_⟩
    · rcases form with v|no
      · exact .inl (views_congr v (fun i j => (eq i j).symm))
      exact .inr (fun i j h => no i j ((eq i j).mp h))
    intro A a
    refine (hit A a).trans ?_
    constructor
    · rintro ⟨i,j,h,p⟩
      exact ⟨i,j,h,(eq i j).mpr p⟩
    rintro ⟨i,j,h,p⟩
    exact ⟨i,j,h,(eq i j).mp p⟩
  · exact fun no i j p => no
      (branch_sparse_collision w ee back face sq miss d R lift up F i j p).1
  intro i j
  have hit := (branch_query w ee back face sq miss Q (views_self Q) i j).2.1 i
    (fun _ => Iff.rfl)
  refine (via.2 i j).trans ?_
  constructor
  · rintro ⟨one,A,a,x,h⟩
    have eq := (hit.2 A (live A a)).mp h
    exact ⟨one,branch_change Q e o d R A _ a (fun u v => (eq u v).symm),
      (f.1 _ A eq).mpr x⟩
  rintro ⟨one,a,x⟩
  exact ⟨one,_,a,x,hit.1⟩

#print axioms branch_sparse_form
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
