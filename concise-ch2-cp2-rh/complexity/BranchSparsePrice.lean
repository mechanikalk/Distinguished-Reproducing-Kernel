import BranchSparseTogether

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

/-- Agreement with the final answer only on the contact inputs
    already forces the full number of single-parent questions.
    The return may erase its route and use other outputs elsewhere. -/
theorem branch_sparse_price (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let orients := fun (lift : ((X → X → Prop) → X → X → Prop)) =>
      (∀ A, SameViews Q A → root A (lift A)) ∧
      ∀ A B, SameViews Q A → SameViews Q B → (equal (lift A) (lift B) ↔ equal A B)
    let direct := fun d R k W =>
      ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ i T, rc_count Q e o i → P i (fun _ => T)) →
        (∀ i j A Y Z V, rc_count Q e o i → IntrinsicSum Q i e j →
          level d R A → P i Y → P i Z →
          (∀ F, binary d R F → (F A → equal (V F) (Y F)) ∧ (¬ F A → equal (V F) (Z F))) →
          P j V) → P k W
    let stream := fun d R (lift : (X → X → Prop) → X → X → Prop)
        (F : (X → X → Prop) → Prop) i j => ∃ A, level d R A ∧ F A ∧ lift A i j
    let unpack := fun (T : X → X → Prop) => cross (paired T)
    let contact := fun (U V : X → X → Prop) => ∃ i j, U i j ∧ V i j
    let appears := fun d R (F : (X → X → Prop) → Prop) T =>
      named T ∧ ∀ A, level d R A → (F A ↔ contact A T)
    let reserve := fun (A T : X → X → Prop) i j => T i j ∨ blank T ∧ A i j
    let oneSource := fun d R F => binary d R F ∧ ∃ T, appears d R F T
    let agreesThere := fun (C : ((X → X → Prop) → Prop) → Prop)
        (Y Z : ((X → X → Prop) → Prop) → X → X → Prop) => ∀ F, C F → equal (Y F) (Z F)
    ∀ t n d p, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      rc_count Q e o p → IntrinsicSum Q p e d → ∀ R, SameViews Q R →
      ∀ lift, orients lift → ∀ h W, direct d R h W →
        (agreesThere (oneSource d R) W (fun F => unpack (stream d R lift F)) →
           ¬ ro_less Q e o h d) ∧
        (∀ A, level d R A →
          agreesThere (oneSource d R) W (fun F => reserve A (unpack (stream d R lift F))) →
            ¬ ro_less Q e o h p) := by
  intro equal move stage level stable binary opposite cross paired blank
  intro named root orients direct stream unpack contact appears reserve oneSource
  intro agreesThere
  intro t n d p two power hp pd R r lift up h W tree
  let point := fun A => fun V => equal A V
  let off := fun _ : X → X → Prop => ¬ Q e e
  obtain ⟨_,base,thin,_⟩ := branch_sparse_domain w ee back face sq miss turn t n d two power R r
  have via := branch_sparse_read w ee back face sq miss d R lift up
  have atPoint (A : X → X → Prop) (a : level d R A) :
      equal (unpack (stream d R lift (point A))) A :=
    ((via _).1 A a (fun _ _ => Iff.rfl) (thin _ (base.2 A a))).2
  have bound := (branch_sparse_sharp w ee back face sq miss turn t n d p
    two power hp pd R r).2.2 h W tree
  constructor
  · intro agrees
    refine bound.2 ?_
    intro A a same
    obtain ⟨j,hit⟩ := (branch_identify w ee (branch_last Q e o d R A a)).1
    have one := ((agrees _ (base.2 A a) e j).trans (atPoint A a e j)).mpr hit
    have z := (agrees _ base.1 e j).mp ((same e j).mpr one)
    obtain ⟨_,_,_,no,_⟩ := ((via off).2 e j).mp z
    exact no ee
  intro A _ agrees
  refine bound.1 ?_
  have pin (B : X → X → Prop) (b : level d R B) : equal (W (point B)) B := by
    obtain ⟨j,hit⟩ := (branch_identify w ee (branch_last Q e o d R B b)).1
    have eq := atPoint B b
    intro i k
    refine (agrees _ (base.2 B b) i k).trans ⟨?_,fun z => .inl ((eq i k).mpr z)⟩
    rintro (z|z)
    · exact (eq i k).mp z
    exact (z.1 e j ((eq e j).mpr hit)).elim
  intro B U b u eq i j
  exact (pin B b i j).symm.trans ((eq i j).trans (pin U u i j))

#print axioms branch_sparse_price
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
