import BranchNestedInputs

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

/-- Include both endpoints. A step ending in the interval begins
    strictly below its upper endpoint. -/
theorem branch_bounds (w : rw_marked Q e o f M D P) :
    let within := fun d i => rc_count Q e o i ∧ ¬ ro_less Q e o d i
    ∀ d, rc_count Q e o d →
      within d o ∧ within d d ∧
      ∀ i j, rc_count Q e o i → IntrinsicSum Q i e j → within d j →
        within d i ∧ ro_less Q e o i d := by
  intro within d hd
  have hz : rc_count Q e o o := rc_null am_refl
  refine ⟨⟨hz,branch_lower w hz hd ((an_group w).reversible.toProbeSum.zero (ra_origin w) d).1⟩,
    ⟨hd,fun h => ro_strict w h am_refl⟩,?_⟩
  intro i j hi step b
  have ij := roc_next w step
  have no : ¬ ro_less Q e o d i := fun h => b.2 (ro_trans w h ij)
  refine ⟨⟨hi,no⟩,?_⟩
  rcases ro_total w (rc_self w hi) (rc_self w hd) with id|p|q
  · exact (b.2 (ro_lt_rows w ij id am_refl)).elim
  · exact p
  exact (no q).elim

/-- An indexing of the actual parents gives a chain of definite
    questions. Adding one index releases exactly one parent up to
    agreement, regardless of the names used by the index relation. -/
theorem branch_input_chain (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → (F U ↔ G U)
    let nested := fun d R (F G : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → F U → G U
    let within := fun d i => rc_count Q e o i ∧ ¬ ro_less Q e o d i
    let chain := fun d R (Z : X → (X → X → Prop) → Prop) =>
      (∀ i, within d i → binary d R (Z i)) ∧
      (∀ U, level d R U → ¬ Z o U) ∧ (∀ U, level d R U → Z d U) ∧
      (∀ i j, within d i → within d j →
        ((sameOn d R (Z i) (Z j) ↔ SameRow Q i j) ∧
        (ro_less Q e o i j → nested d R (Z i) (Z j) ∧ ∃ A, level d R A ∧ Z j A ∧ ¬ Z i A))) ∧
      ∀ i j, rc_count Q e o i → IntrinsicSum Q i e j → within d j →
        ∃ A, level d R A ∧ ¬ Z i A ∧
          ∀ U, level d R U → (Z j U ↔ Z i U ∨ equal A U)
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R → ∃ Z, chain d R Z := by
  intro equal move stage level stable binary sameOn nested within chain t n d two power R r
  have hd := (branch_power_cancel w two power).1
  obtain ⟨x,ax,live,ex,_⟩ := branch_lift w ee r
  obtain ⟨I,full,onto,faith⟩ := branch_tables w two power ax live
  have index (U : X → X → Prop) : level d R U ↔ ∃ i, I i U := by
    refine Iff.trans ?_ (onto U)
    constructor
    · rintro ⟨_,y,ey,s,b,eb,p⟩
      exact ⟨s,b,eb,rpow_move w p am_refl am_refl (fun i => (ey i).symm.trans (ex i))⟩
    exact fun u => ⟨r,x,ex,u⟩
  let Z := fun i A => ∃ k U, I k U ∧ equal U A ∧ ro_less Q e o k i
  have test (A : X → X → Prop) (k : X) (a : I k A) (i : X) : Z i A ↔ ro_less Q e o k i := by
    refine ⟨?_,fun h => ⟨k,A,a,fun _ _ => Iff.rfl,h⟩⟩
    rintro ⟨l,U,u,eq,lt⟩
    exact ro_lt_rows w lt (((faith l U u).2.2 k A a).mpr eq) am_refl
  have inc (i j : X) (bi : within d i) (bj : within d j) (ij : ro_less Q e o i j) :
      nested d R (Z i) (Z j) ∧ ∃ A, level d R A ∧ Z j A ∧ ¬ Z i A := by
    have low : ro_less Q e o i d := by
      rcases ro_total w (rc_self w bj.1) (rc_self w hd) with eq|lt|gt
      · exact ro_lt_rows w ij am_refl eq
      · exact ro_trans w ij lt
      exact (bj.2 gt).elim
    obtain ⟨A,a⟩ := full i bi.1 low
    refine ⟨?_,A,(index A).mpr ⟨i,a⟩,(test A i a j).mpr ij,
      fun p => ro_strict w ((test A i a i).mp p) am_refl⟩
    rintro U _ ⟨k,V,v,eq,lt⟩
    exact ⟨k,V,v,eq,ro_trans w lt ij⟩
  refine ⟨Z,?_,?_,?_,?_,?_⟩
  · intro i bi
    constructor
    · intro U V uv
      constructor
      · rintro ⟨k,A,a,au,lt⟩
        exact ⟨k,A,a,fun x y => (au x y).trans (uv x y),lt⟩
      rintro ⟨k,A,a,av,lt⟩
      exact ⟨k,A,a,fun x y => (av x y).trans (uv x y).symm,lt⟩
    intro A v
    obtain ⟨k,a⟩ := (index A).mp v
    rcases ro_total w (rc_self w (faith k A a).1) (rc_self w bi.1) with eq|lt|gt
    · exact .inr (fun p => ro_strict w ((test A k a i).mp p) eq)
    · exact .inl ((test A k a i).mpr lt)
    exact .inr (fun p => ro_reverse w gt ((test A k a i).mp p))
  · rintro _ _ ⟨k,U,u,_,lt⟩
    exact branch_lower w (rc_null am_refl) (faith k U u).1
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) k).1 lt
  · intro A a
    obtain ⟨k,u⟩ := (index A).mp a
    exact (test A k u d).mpr (faith k A u).2.1
  · intro i j bi bj
    refine ⟨⟨?_,?_⟩,inc i j bi bj⟩
    · intro same
      rcases ro_total w (rc_self w bi.1) (rc_self w bj.1) with eq|lt|gt
      · exact eq
      · obtain ⟨A,a,h,no⟩ := (inc i j bi bj lt).2
        exact (no ((same A a).mpr h)).elim
      obtain ⟨A,a,h,no⟩ := (inc j i bj bi gt).2
      exact (no ((same A a).mp h)).elim
    intro eq A a
    obtain ⟨k,u⟩ := (index A).mp a
    exact (test A k u i).trans (Iff.trans
      ⟨fun h => ro_lt_rows w h am_refl eq,fun h => ro_lt_rows w h am_refl (am_rev eq)⟩ (test A k u j).symm)
  intro i j hi step bj
  have low := ((branch_bounds w d hd).2.2 i j hi step bj).2
  obtain ⟨A,a⟩ := full i hi low
  refine ⟨A,(index A).mpr ⟨i,a⟩,fun p => ro_strict w ((test A i a i).mp p) am_refl,?_⟩
  intro U v
  obtain ⟨k,u⟩ := (index U).mp v
  have eq := (faith i A a).2.2 k U u
  constructor
  · intro p
    rcases branch_cut_successor w hi step (faith k U u).1 ((test U k u j).mp p) with lt|ki
    · exact .inl ((test U k u i).mpr lt)
    exact .inr (eq.mp (am_rev ki))
  rintro (p|p)
  · exact (test U k u j).mpr (ro_trans w ((test U k u i).mp p) (roc_next w step))
  exact (test U k u j).mpr (ro_lt_rows w (roc_next w step) (eq.mpr p) am_refl)

#print axioms branch_bounds
#print axioms branch_input_chain
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
