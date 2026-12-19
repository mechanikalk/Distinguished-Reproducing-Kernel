import BranchLocalStart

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

/-- A record of the union of two supports is determined by their
    two records. In the current context it also determines every
    reading made available by the local combination. -/
theorem branch_local_join (Q : X → X → Prop) (e o : X) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let fits := fun d R b (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → level b Q (W F)
    let tracks := fun d R (H : (X → X → Prop) → Prop) (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G →
        (equal (W F) (W G) ↔ ∀ U, level d R U → H U → (F U ↔ G U))
    let stored := fun d R b H V => binary d R H ∧ fits d R b V ∧ tracks d R H V
    let records := fun d R b => ∀ H, binary d R H → ∃ V, stored d R b H V
    let recorded := fun d R b V => ∃ H, stored d R b H V
    let covers := fun d R b (C : (((X → X → Prop) → Prop) → Prop)) (S T : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) =>
      ∀ M, S M → ∃ H V, stored d R b H V ∧ T V ∧
        ∀ F G, C F → C G → equal (V F) (V G) → equal (M F) (M G)
    let enlarge := fun (C : (((X → X → Prop) → Prop) → Prop)) (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) (V W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      S W ∨ ∀ F G, C F → C G → equal (V F) (V G) → equal (W F) (W G)
    let mix := fun (C : (((X → X → Prop) → Prop) → Prop)) (Y Z V : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, C F → C G → equal (Y F) (Y G) → equal (Z F) (Z G) → equal (V F) (V G)
    let derives := fun d R (Y Z : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G → equal (Y F) (Y G) → equal (Z F) (Z G)
    let put := fun d R (L : (((X → X → Prop) → Prop) → X → X → Prop) → Prop) V W =>
      L W ∨ derives d R V W
    let combines := fun d R (Y Z V : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G →
        equal (Y F) (Y G) → equal (Z F) (Z G) → equal (V F) (V G)
    ∀ d R b, records d R b →
      ∀ (C : ((X → X → Prop) → Prop) → Prop) S T,
        (∀ F, C F → binary d R F) → covers d R b C S T →
        ∀ Y Z V, S Y → S Z → mix C Y Z V →
          ∃ U W A, T U ∧ T W ∧ recorded d R b U ∧ recorded d R b W ∧ recorded d R b A ∧
            combines d R U W A ∧
            covers d R b C (enlarge C S V) (put d R T A) := by
  intro equal move stage level stable binary fits tracks stored records recorded covers enlarge mix
  intro derives put combines d R b save C S T inside cover Y Z V y z law
  obtain ⟨H,U,⟨h,fitU,first⟩,u,readY⟩ := cover Y y
  obtain ⟨J,W,⟨j,fitW,second⟩,w,readZ⟩ := cover Z z
  let K := fun A => H A ∨ J A
  have allowed : binary d R K := by
    constructor
    · intro A B eq
      have x := h.1 A B eq
      have y := j.1 A B eq
      constructor
      · rintro (p|q)
        · exact .inl (x.mp p)
        exact .inr (y.mp q)
      rintro (p|q)
      · exact .inl (x.mpr p)
      exact .inr (y.mpr q)
    intro A a
    rcases h.2 A a with p|p
    · exact .inl (.inl p)
    rcases j.2 A a with q|q
    · exact .inl (.inr q)
    exact .inr (fun hit => q (hit.resolve_left p))
  obtain ⟨A,record⟩ := save K allowed
  have both := record.2.2
  refine ⟨U,W,A,u,w,⟨H,h,fitU,first⟩,⟨J,j,fitW,second⟩,⟨K,record⟩,?_,?_⟩
  · intro F G f g left right
    refine (both F G f g).mpr ?_
    rintro B a (p|q)
    · exact (first F G f g).mp left B a p
    exact (second F G f g).mp right B a q
  intro M m
  rcases m with old|via
  · obtain ⟨I,B,data,ready,read⟩ := cover M old
    exact ⟨I,B,data,.inl ready,read⟩
  refine ⟨K,A,record,.inr (fun _ _ _ _ eq => eq),?_⟩
  intro F G f g eq
  have bf := inside F f
  have bg := inside G g
  have agree := (both F G bf bg).mp eq
  have left := (first F G bf bg).mpr (fun B a p => agree B a (.inl p))
  have right := (second F G bf bg).mpr (fun B a q => agree B a (.inr q))
  exact via F G f g (law F G f g (readY F G f g left) (readZ F G f g right))

#print axioms branch_local_join
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
