import BranchPartialWitness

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

/-- Index just the retained parents. Each successor adds one parent
    up to agreement and doubles the interval of output marks. -/
theorem branch_local_interval (w : rw_marked Q e o f M D P) (ee : Q e e) :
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
    let marks := fun t i A => SameViews Q A ∧ ∃ a, move A e a ∧ rpow_at Q e o t i a
    let choose := fun (p : Prop) (U V : X → X → Prop) i j => (p ∧ U i j) ∨ (¬ p ∧ V i j)
    let built := fun d R W =>
      ∀ P : (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ T, SameViews Q T → P (fun _ => T)) →
        (∀ A U V, level d R A → SameViews Q U → SameViews Q V →
          P (fun F => choose (F A) U V)) →
        (∀ Y Z, P Y → P Z → P (fun F => ReadThrough Q (Y F) (Z F))) → P W
    let fills := fun t d R b (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      (∀ F, binary d R F → ∃ i, rc_count Q e o i ∧ ro_less Q e o i b ∧ marks t i (W F)) ∧
      ∀ i, rc_count Q e o i → ro_less Q e o i b → ∃ F, binary d R F ∧ marks t i (W F)
    let tracks := fun d R (H : (X → X → Prop) → Prop) (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F G, binary d R F → binary d R G →
        (equal (W F) (W G) ↔ ∀ U, level d R U → H U → (F U ↔ G U))
    ∀ t d p, IntrinsicSum Q e e t → rc_count Q e o p →
      ∀ R H, binary d R H → indexed p (fun U => level d R U ∧ H U) →
        ∀ b, rpow_at Q e o t p b →
          ∃ W, built d R W ∧ fills t d R b W ∧ tracks d R H W := by
  intro equal move stage level stable binary indexed marks choose built fills tracks
  intro t d p two hp R H ok
  rintro ⟨I,full,onto,faith⟩ b count
  let Z := fun i A => ∃ k U, I k U ∧ equal U A ∧ ro_less Q e o k i
  have keep (i : X) : stable (Z i) := by
    intro U V uv
    constructor
    · rintro ⟨k,A,a,au,lt⟩
      exact ⟨k,A,a,fun x y => (au x y).trans (uv x y),lt⟩
    rintro ⟨k,A,a,av,lt⟩
    exact ⟨k,A,a,fun x y => (av x y).trans (uv x y).symm,lt⟩
  have last (U : X → X → Prop) (u : level d R U) : Z p U ↔ H U := by
    constructor
    · rintro ⟨k,V,v,vu,_⟩
      exact (ok.1 V U vu).mp ((onto V).mpr ⟨k,v⟩).2
    intro h
    obtain ⟨k,v⟩ := (onto U).mp ⟨u,h⟩
    exact ⟨k,U,v,fun _ _ => Iff.rfl,(faith k U v).2.1⟩
  obtain ⟨lo,hi,prev⟩ := branch_bounds w p hp
  have ht := an_sum_axis w am_unit am_unit two
  have gen := (branch_marks w ee t two).1
  have build : ¬ ro_less Q e o p p →
      ∃ W, built d R W ∧ fills t d R b W ∧ tracks d R (Z p) W := by
    refine rpow_induct count (fun i k => ¬ ro_less Q e o p i →
      ∃ W, built d R W ∧ fills t d R k W ∧ tracks d R (Z i) W) ?_ ?_
    · intro i k io ke _
      have empty (U : X → X → Prop) : ¬ Z i U := by
        rintro ⟨j,V,v,_,lt⟩
        exact branch_lower w lo.1 (faith j V v).1
          ((an_group w).reversible.toProbeSum.zero (ra_origin w) j).1 (ro_lt_rows w lt am_refl io)
      have oe := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
      refine ⟨fun _ => Q,fun _ fixed _ _ => fixed Q (views_self Q),⟨?_,?_⟩,?_⟩
      · exact fun _ _ => ⟨o,lo.1,ro_lt_rows w (roc_next w oe) am_refl (am_rev ke),gen⟩
      · intro j hj lt
        have jo := branch_first w hj (ro_lt_rows w lt am_refl ke)
        exact ⟨fun _ => Q e e,⟨fun _ _ _ => Iff.rfl,fun _ _ => .inl ee⟩,
          views_self Q,e,fun _ => Iff.rfl,rpow_null ht jo am_refl⟩
      exact fun _ _ _ _ => ⟨fun _ U _ h => (empty U h).elim,fun _ _ _ => Iff.rfl⟩
    intro i j k m prior ih step prod lim
    have ci := rpow_count prior
    obtain ⟨bi,low⟩ := prev i j ci step ⟨rc_succ ci step,lim⟩
    obtain ⟨W,y,range,cmp⟩ := ih bi.2
    obtain ⟨A,a⟩ := full i ci low
    have no : ¬ Z i A := by
      rintro ⟨l,U,u,ua,lt⟩
      exact ro_strict w lt (((faith l U u).2.2 i A a).mpr ua)
    have add (U : X → X → Prop) (_ : level d R U) : Z j U ↔ Z i U ∨ equal A U := by
      constructor
      · rintro ⟨l,V,v,vu,lt⟩
        rcases branch_cut_successor w ci step (faith l V v).1 lt with li|li
        · exact .inl ⟨l,V,v,vu,li⟩
        have av := ((faith i A a).2.2 l V v).mp (am_rev li)
        exact .inr (fun x y => (av x y).trans (vu x y))
      rintro (⟨l,V,v,vu,lt⟩|au)
      · exact ⟨l,V,v,vu,ro_trans w lt (roc_next w step)⟩
      exact ⟨i,A,a,au,roc_next w step⟩
    have kk := ad_right w (an_group w) two am_one_left am_one_left prod
    have hk := (branch_power_cancel w two prior).1
    have live := (branch_positive_power w (ro_rise w (ro_unit w).1 (ro_unit w) two) prior).2
    exact branch_double_range w ee t d k m two hk live kk R A (Z i) (Z j)
      ((onto A).mpr ⟨i,a⟩).1 (keep i) no add W y range cmp
  obtain ⟨W,y,range,cmp⟩ := build hi.2
  exact ⟨W,y,range,fun F G f g => (cmp F G f g).trans
    ⟨fun h U u hit => h U u ((last U u).mpr hit),fun h U u hit => h U u ((last U u).mp hit)⟩⟩

#print axioms branch_local_interval
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
