import BranchCutoff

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

/-- Every accepted prefix lifts along every remaining branch. The
    exact count of distinct comparison results is the power belonging
    to the retained depth, counted by the same rows as the terminals. -/
theorem branch_context_count (w : rw_marked Q e o f M D P) (ee : Q e e)
    (supply : ∀ x, Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ i, Contact.A Q e i →
        (S x i ↔ ReadThrough Q T (ReadThrough Q S T) e i)) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let same := fun d (F : (X → X → Prop) → Prop) U V =>
      ∀ A, level d Q A → (F (ReadThrough Q A U) ↔ F (ReadThrough Q A V))
    let cut := fun t n d R (F : (X → X → Prop) → Prop) j k q h (G : (X → X → Prop) → Prop) =>
      IntrinsicSum Q j k n ∧ rpow_at Q e o t j q ∧ rpow_at Q e o t k h ∧ binary q R G ∧
      (∀ U, level d R U ↔ ∃ A, level q R A ∧ level h A U) ∧
      (∀ A, level q R A → ∀ U, level h A U → (F U ↔ G A)) ∧
      (∀ A B, level q R A → level q R B → (same q G A B ↔ equal A B)) ∧
      ∀ A B U V, level q R A → level q R B → level h A U → level h B V →
        (same d F U V ↔ equal A B)
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R → ∀ F j k q h G, cut t n d R F j k q h G →
        (finds d R F ↔ finds q R G) ∧
        (∀ A, level q R A → (∃ U, level h A U) ∧
          (G A ↔ ∀ U, level h A U → level d R U ∧ F U)) ∧
        ∃ I : X → (X → X → Prop) → Prop,
          (∀ i, rc_count Q e o i → ro_less Q e o i q → ∃ U, I i U) ∧
          (∀ U, level d R U ↔ ∃ i, I i U) ∧
          ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i q ∧
            ∀ l V, I l V → (SameRow Q i l ↔ same d F U V) := by
  intro equal move stage level stable binary same cut finds t n d two _ R r F j k q h G
  rintro ⟨_,jq,kh,_,cover,read,_,cmp⟩
  have extend (A : X → X → Prop) (a : level q R A) : ∃ U, level h A U := by
    have v := branch_last Q e o q R A a
    obtain ⟨x,ax,live,ex,_⟩ := branch_lift w ee v
    obtain ⟨U,u⟩ := (branch_path w ee two supply).2 k h kh x ax live
    exact ⟨U,v,x,ex,u⟩
  refine ⟨?_,?_,?_⟩
  · constructor
    · rintro ⟨U,u,p⟩
      obtain ⟨A,a,z⟩ := (cover U).mp u
      exact ⟨A,a,(read A a U z).mp p⟩
    rintro ⟨A,a,p⟩
    obtain ⟨U,z⟩ := extend A a
    exact ⟨U,(cover U).mpr ⟨A,a,z⟩,(read A a U z).mpr p⟩
  · intro A a
    obtain ⟨U,u⟩ := extend A a
    exact ⟨⟨U,u⟩,fun p V v => ⟨(cover V).mpr ⟨A,a,v⟩,(read A a V v).mpr p⟩,
      fun all => (read A a U u).mp (all U u).2⟩
  obtain ⟨x,ax,live,ex,_⟩ := branch_lift w ee r
  obtain ⟨J,full,onto,faith⟩ := branch_tables w two jq ax live
  have index (A : X → X → Prop) : level q R A ↔ ∃ i, J i A := by
    refine Iff.trans ?_ (onto A)
    constructor
    · rintro ⟨_,y,ey,s,a,ea,ay⟩
      exact ⟨s,a,ea,rpow_move w ay am_refl am_refl (fun i => (ey i).symm.trans (ex i))⟩
    exact fun z => ⟨r,x,ex,z⟩
  let I := fun i U => ∃ A, J i A ∧ level h A U
  refine ⟨I,?_,?_,?_⟩
  · intro i hi lt
    obtain ⟨A,a⟩ := full i hi lt
    obtain ⟨U,u⟩ := extend A ((index A).mpr ⟨i,a⟩)
    exact ⟨U,A,a,u⟩
  · intro U
    refine (cover U).trans ?_
    constructor
    · rintro ⟨A,a,u⟩
      obtain ⟨i,z⟩ := (index A).mp a
      exact ⟨i,A,z,u⟩
    rintro ⟨i,A,z,u⟩
    exact ⟨A,(index A).mpr ⟨i,z⟩,u⟩
  rintro i U ⟨A,a,u⟩
  obtain ⟨hi,lt,test⟩ := faith i A a
  refine ⟨hi,lt,?_⟩
  rintro l V ⟨B,b,v⟩
  exact (test l B b).trans
    (cmp A B U V ((index A).mpr ⟨i,a⟩) ((index B).mpr ⟨l,b⟩) u v).symm

#print axioms branch_context_count
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
