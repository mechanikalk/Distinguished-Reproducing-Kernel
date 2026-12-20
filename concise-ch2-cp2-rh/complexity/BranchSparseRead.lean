import BranchSparseNative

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

/-- The positive entries surviving the paired passage are exactly
    the marked parent entries when all marked parents agree. This
    calculation needs neither a choice of input nor a test of its size. -/
theorem branch_sparse_read (w : rw_marked Q e o f M D P) (ee : Q e e)
    (back : ∀ i j, Q i j ↔ Links L i j)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let opposite := fun x y => ∃ a b c g,
      ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
      ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
      IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
    let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
    let paired := fun U => ReadThrough Q U (cross U)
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
    ∀ d R lift, orients lift → ∀ F,
      (∀ A, level d R A → F A → sparse d R F →
        equal (stream d R lift F) (lift A) ∧ equal (unpack (stream d R lift F)) A) ∧
      ∀ i j, unpack (stream d R lift F) i j ↔ sparse d R F ∧ raw d R F i j := by
  intro equal move stage level opposite cross paired root orients stream
  intro sparse unpack raw
  intro d R lift up F
  have live := branch_last Q e o d R
  have law (A : X → X → Prop) (a : level d R A) (x : F A) (one : sparse d R F) :
      equal (stream d R lift F) (lift A) ∧ equal (unpack (stream d R lift F)) A := by
    have eq : equal (stream d R lift F) (lift A) := by
      intro i j
      refine ⟨?_,fun h => ⟨A,a,x,h⟩⟩
      rintro ⟨B,b,y,h⟩
      exact ((up.2 B A (live B b) (live A a)).mpr (one B A b a y x) i j).mp h
    have child := up.1 A (live A a)
    have via := (branch_paired_reading w ee back face sq miss _ child.1).2.2.1
    have crossEq := branch_cross_congr Q e o f
    have pairEq := branch_product_congr (Q:=Q) eq (crossEq _ _ eq)
    exact ⟨eq,fun i j => (crossEq _ _ pairEq i j).trans ((via i j).trans (child.2 i j))⟩
  refine ⟨law,?_⟩
  intro i j
  constructor
  · intro hit
    obtain ⟨k,op,p⟩ := hit
    obtain ⟨one,A,a,x⟩ := branch_sparse_collision w ee back face sq miss d R lift up F k j p
    exact ⟨one,A,a,x,((law A a x one).2 i j).mp ⟨k,op,p⟩⟩
  rintro ⟨one,A,a,x,t⟩
  exact ((law A a x one).2 i j).mpr t

#print axioms branch_sparse_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
