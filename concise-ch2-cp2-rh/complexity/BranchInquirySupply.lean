import BranchInquiryCells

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

/-- Realize the common default and the separate answers
    on a fixed set of parents. Removing one parent from the
    indexing gives the remaining bound on the negative branch. -/
theorem branch_inquiry_supply (w : rw_marked Q e o f M D P) (ee : Q e e) :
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
    let readsParents := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (J : (((X → X → Prop) → Prop) → Prop) → Prop) =>
      (∀ B, J B → (∀ F, C F → B F ∨ ¬ B F) ∧ ∃ A, level d R A ∧
        ∀ F G, C F → C G → (F A ↔ G A) → (B F ↔ B G)) ∧
      ∀ A, level d R A → ∃ B, J B ∧ ∀ F, C F → (B F ↔ F A)
    let inquiries := fun (C : ((X → X → Prop) → Prop) → Prop)
        (J : (((X → X → Prop) → Prop) → Prop) → Prop) h V =>
      ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ i T, rc_count Q e o i → P i (fun _ => T)) →
        (∀ i j B Y Z W, rc_count Q e o i → IntrinsicSum Q i e j → J B → P i Y → P i Z →
          (∀ F, C F → (B F → equal (W F) (Y F)) ∧ (¬ B F → equal (W F) (Z F))) →
          P j W) → P h V
    let agreeable := fun (L : ((X → X → Prop) → Prop) → (X → X → Prop) → Prop) F T =>
      ∀ U, equal T U → L F U
    let delivers := fun C J h L => ∃ V, inquiries C J h V ∧ ∀ F, C F → agreeable L F (V F)
    let plan := fun d R (C : ((X → X → Prop) → Prop) → Prop) h L =>
      ∃ H k T, binary d R H ∧ (∀ A, H A → level d R A) ∧ rc_count Q e o k ∧
        ¬ ro_less Q e o h k ∧ indexed k H ∧
        (∀ F, C F → (∀ A, H A → ¬ F A) → agreeable L F T) ∧
        ∀ A, H A → ∃ U, ∀ F, C F → F A → agreeable L F U
    ∀ d R C J, (∀ F, C F → binary d R F) → readsParents d R C J →
      ∀ h, rc_count Q e o h → ∀ L, plan d R C h L → delivers C J h L := by
  intro equal move stage level stable binary indexed readsParents inquiries agreeable
  intro delivers plan
  intro d R C J inputs tests h hh L data
  obtain ⟨H,k,T,_,inside,hk,limit,idx,silent,labels⟩ := data
  let choose := fun (p : Prop) (U V : X → X → Prop) i j => (p ∧ U i j) ∨ (¬ p ∧ V i j)
  let build := fun i => ∀ k, rc_count Q e o k → ¬ ro_less Q e o i k →
    ∀ H : (X → X → Prop) → Prop, (∀ U, H U → level d R U) → indexed k H →
    ∀ L, (∀ F, C F → (∀ A, H A → ¬ F A) → agreeable L F T) →
      (∀ A, H A → ∃ U, ∀ F, C F → F A → agreeable L F U) → delivers C J i L
  have empty (i k : X) (hi : rc_count Q e o i) (ko : SameRow Q k o)
      (H : (X → X → Prop) → Prop) (idx : indexed k H)
      (L : ((X → X → Prop) → Prop) → (X → X → Prop) → Prop)
      (silent : ∀ F, C F → (∀ A, H A → ¬ F A) → agreeable L F T) :
      delivers C J i L := by
    refine ⟨fun _ => T,fun _ leaf _ => leaf i T hi,?_⟩
    intro F f
    refine silent F f ?_
    intro A a
    obtain ⟨I,_,onto,faith⟩ := idx
    obtain ⟨j,v⟩ := (onto A).mp a
    exact ((branch_bounds w j (faith j A v).1).1.2
      (ro_lt_rows w (faith j A v).2.1 am_refl ko)).elim
  refine rc_induct hh build ?_ ?_ k hk limit H inside idx L silent labels
  · intro i io k hk limit H _ idx L silent _
    rcases rc_cases hk with ko|⟨p,hp,step⟩
    · exact empty i k (rc_null io) ko H idx L silent
    exact (limit ((roc_gap w (rc_null io) hk).mpr
      ⟨k,hk,roc_live w hp step,an_swap w ((rc_add_zero w io).mpr am_refl)⟩)).elim
  intro i j hi ih step k hk limit H inside idx L silent labels
  rcases rc_cases hk with ko|⟨p,hp,pk⟩
  · exact empty j k (rc_succ hi step) ko H idx L silent
  have member : ∃ B, H B := by
    obtain ⟨I,full,onto,_⟩ := idx
    obtain ⟨B,b⟩ := full p hp (roc_next w pk)
    exact ⟨B,(onto B).mpr ⟨p,b⟩⟩
  obtain ⟨B,b⟩ := member
  obtain ⟨q,hq,qk,rest⟩ := branch_delete w k hk H idx B b
  have bound : ¬ ro_less Q e o i q := by
    intro low
    rcases ro_total w (rc_self w (rc_succ hi step)) (rc_self w hk) with same|lt|gt
    · exact ro_strict w low (rc_injective w step qk same)
    · exact limit lt
    rcases branch_cut_successor w hi step hq (ro_trans w (roc_next w qk) gt) with qi|qi
    · exact ro_reverse w low qi
    exact ro_strict w low (am_rev qi)
  let later := fun (F : (X → X → Prop) → Prop) U => ¬ F B → L F U
  have onMiss (F : (X → X → Prop) → Prop) (f : C F)
      (none : ∀ A, H A ∧ ¬ equal B A → ¬ F A) : agreeable later F T := by
    intro U eq no
    refine silent F f ?_ U eq
    intro A a
    rcases (branch_table_test w ee d R B (inside B b)).2 A (inside A a) with same|apart
    · exact fun hit => no (((inputs F f).1 B A same).mpr hit)
    exact none A ⟨a,apart⟩
  have remaining (A : X → X → Prop) (a : H A ∧ ¬ equal B A) :
      ∃ U, ∀ F, C F → F A → agreeable later F U := by
    obtain ⟨U,ok⟩ := labels A a.1
    exact ⟨U,fun F f hit V eq _ => ok F f hit V eq⟩
  obtain ⟨Z,sub,good⟩ := ih q hq bound (fun A => H A ∧ ¬ equal B A)
    (fun A a => inside A a.1) rest later onMiss remaining
  obtain ⟨U,ok⟩ := labels B b
  obtain ⟨ask,available,read⟩ := tests.2 B (inside B b)
  let V := fun F => choose (ask F) U (Z F)
  have gate (F : (X → X → Prop) → Prop) := branch_gate X (ask F) (ask F) U (Z F) U (Z F)
  refine ⟨V,?_,?_⟩
  · intro P leaf split
    exact split i j ask (fun _ => U) Z V hi step available (leaf i U hi) (sub P leaf split)
      (fun F _ => ⟨(gate F).1,(gate F).2.1⟩)
  intro F f A eq
  rcases (tests.1 ask available).1 F f with yes|no
  · exact ok F f ((read F f).mp yes) A (fun x y => ((gate F).1 yes x y).symm.trans (eq x y))
  exact good F f A (fun x y => ((gate F).2.1 no x y).symm.trans (eq x y))
    (fun hit => no ((read F f).mpr hit))

#print axioms branch_inquiry_supply
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
