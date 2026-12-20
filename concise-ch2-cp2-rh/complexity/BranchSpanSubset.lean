import BranchSpanLeast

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

/-- Filter an indexed level by a definite predicate. At each accepted
    index include every agreeing name. The resulting indexing covers
    precisely the accepted tables and never exceeds the original count. -/
theorem branch_span_subset (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let indexed := fun d (F : (X → X → Prop) → Prop) =>
      ∃ I : X → (X → X → Prop) → Prop,
        (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
        (∀ U, F U ↔ ∃ i, I i U) ∧
        ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
          ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
    ∀ m S, rc_count Q e o m → indexed m (level m S) → ∀ H, binary m S H →
      ∃ k, rc_count Q e o k ∧ ¬ ro_less Q e o m k ∧
        indexed k (fun A => level m S A ∧ H A) := by
  intro equal move stage level stable binary indexed
  rintro m S hm ⟨I,full,onto,faith⟩ H test
  let span := fun j => ∃ T, binary m S T ∧ (∀ A, T A → level m S A ∧ H A) ∧
    (∀ i A, I i A → ro_less Q e o i j → H A → T A) ∧
    ∃ k, rc_count Q e o k ∧ ¬ ro_less Q e o j k ∧ indexed k T
  have all : span m := by
    obtain ⟨_,top,prev⟩ := branch_bounds w m hm
    refine rc_induct hm (fun j => ¬ ro_less Q e o m j → span j) ?_ ?_ top.2
    · intro j jo _
      let off := fun _ : X → X → Prop => ¬ Q e e
      have zero : binary m S off := ⟨fun _ _ _ => Iff.rfl,fun _ _ => .inr (fun p => p ee)⟩
      have low := (branch_bounds w j (rc_null jo)).1
      refine ⟨off,zero,fun _ p => (p ee).elim,?_,o,low.1,low.2,
        fun _ U => off U,?_,?_,?_⟩
      · intro i A a lt _
        exact ((branch_bounds w i (faith i A a).1).1.2 (ro_lt_rows w lt am_refl jo)).elim
      · intro i hi lt
        exact ((branch_bounds w i hi).1.2 lt).elim
      · intro U
        refine ⟨fun p => ⟨o,p⟩,?_⟩
        rintro ⟨_,p⟩
        exact p
      exact fun _ _ p => (p ee).elim
    intro i j hi ih step lim
    obtain ⟨bi,lt⟩ := prev i j hi step ⟨rc_succ hi step,lim⟩
    obtain ⟨A,a⟩ := full i hi lt
    have live := (onto A).mpr ⟨i,a⟩
    obtain ⟨T,ok,inside,old,k,hk,le,idx⟩ := ih bi.2
    have cut (l : X) (B : X → X → Prop) (v : I l B) (less : ro_less Q e o l j)
        (hit : H B) : T B ∨ equal A B := by
      rcases branch_cut_successor w hi step (faith l B v).1 less with low|li
      · exact .inl (old l B v low hit)
      exact .inr (((faith i A a).2.2 l B v).mp (am_rev li))
    rcases test.2 A live with yes|no
    · obtain ⟨good,size⟩ := branch_extend_support w ee m S A live i j hi step T ok k hk le idx
      refine ⟨fun B => T B ∨ equal A B,good,?_,cut,size⟩
      rintro B (t|eq)
      · exact inside B t
      exact ⟨branch_change Q e o m S A B live eq,(test.1 A B eq).mp yes⟩
    refine ⟨T,ok,inside,?_,k,hk,fun h => le (ro_trans w (roc_next w step) h),idx⟩
    intro l B v less hit
    exact (cut l B v less hit).resolve_right (fun eq => no ((test.1 A B eq).mpr hit))
  obtain ⟨T,_,inside,cover,k,hk,le,J,fill,ontoT,pin⟩ := all
  refine ⟨k,hk,le,J,fill,?_,pin⟩
  intro A
  refine Iff.trans ?_ (ontoT A)
  refine ⟨?_,inside A⟩
  rintro ⟨a,hit⟩
  obtain ⟨i,u⟩ := (onto A).mp a
  exact cover i A u (faith i A u).2.1 hit

#print axioms branch_span_subset
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
