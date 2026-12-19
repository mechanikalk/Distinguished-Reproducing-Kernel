import BranchSuccessor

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

/-- Iterate the same orientation-free operation on all inputs.
    The trace tests every property propagated from the starting table
    by a single application of next at each recovered successor. -/
theorem branch_iterate (w : rw_marked Q e o f M D P) (ee : Q e e)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (two : IntrinsicSum Q e e t) (power : rpow_at Q e o t n d) :
    let root := fun (R T : X → X → Prop) =>
      SameViews Q T ∧ ∀ i j, ReadThrough Q T T i j ↔ R i j
    let fixed := fun T : X → X → Prop => ∀ i j, T i j ↔ T j i
    let hit := fun T : X → X → Prop => ∃ z, T z z
    let good := fun U => fixed U → hit U
    let row := fun (U : X → X → Prop) a => ∀ j, U e j ↔ Q a j
    let compute := fun i x a =>
      (∃ b r y, ap_value Q e o x x b ∧ ro_positive Q e o r ∧ am_mul Q e o r r b ∧
        IntrinsicSum Q x r y ∧
        ((SameRow Q y o ∧ ∃ s, ro_positive Q e o s ∧ am_mul Q e o s s r ∧ am_mul Q e o i s a) ∨
         (¬ SameRow Q y o ∧ ∃ z p d, am_star Q e o y z ∧ IntrinsicSum Q y z p ∧
           ro_positive Q e o d ∧ am_mul Q e o d d p ∧ am_mul Q e o a d y)))
    let run := fun i R u v =>
      ∃ x a z, row R x ∧ compute i x a ∧ am_mul Q e o a u z ∧ Q z v
    let next := run o
    let safe := fun R => SameViews Q R ∧ good R
    let stage := fun d x (T : X → X → Prop) =>
      SameViews Q T ∧ ∃ a, row T a ∧ rpow_at Q e o a d x
    let trace := fun (F : (X → X → Prop) → X → X → Prop) n =>
      ∀ R, ∀ C : X → (X → X → Prop) → Prop,
        (∀ j, SameRow Q j o → C j R) →
        (∀ j k U, rc_count Q e o j → IntrinsicSum Q j e k → C j U → C k (next U)) →
        C n (F R)
    (∃ I, root (Links K) I) →
    rc_count Q e o d ∧
    ∃ F : (X → X → Prop) → X → X → Prop, trace F n ∧
      (∀ R, safe R → safe (F R) ∧ ∀ x, row R x → stage d x (F R)) ∧
      (∀ R S, safe R → safe S →
        ((∀ u v, F R u v ↔ F S u v) ↔ (∀ u v, R u v ↔ S u v))) := by
  intro root fixed hit good row compute run next safe stage trace turn
  obtain ⟨step,test⟩ := branch_successor w ee face turn
  refine rpow_induct power (fun i m => rc_count Q e o m ∧
    ∃ F : (X → X → Prop) → X → X → Prop, trace F i ∧
      (∀ R, safe R → safe (F R) ∧ ∀ x, row R x → stage m x (F R)) ∧
      (∀ R S, safe R → safe S →
        ((∀ u v, F R u v ↔ F S u v) ↔ (∀ u v, R u v ↔ S u v)))) ?_ ?_
  · intro i m io me
    have he : rc_count Q e o e :=
      rc_succ (rc_null am_refl) (((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1)
    refine ⟨branch_count_row w he (am_rev me),fun R => R,fun R C init _ => init i io,?_,fun _ _ _ _ => Iff.rfl⟩
    intro R r
    refine ⟨r,?_⟩
    intro x ex
    have ax := (branch_action w ee r.1 ex).1
    exact ⟨r.1,x,ex,rpow_move w (rpow_one w ax) am_refl (am_rev me) am_refl⟩
  intro i j k m prev ih ij prod
  obtain ⟨hk,F,path,all,inj⟩ := ih
  have kk := ad_right w (an_group w) two am_one_left am_one_left prod
  refine ⟨branch_add w hk hk kk,fun R => next (F R),?_,?_,?_⟩
  · intro R C init advance
    exact advance i j (F R) (rpow_count prev) ij (path R C init advance)
  · intro R r
    obtain ⟨h,start⟩ := all R r
    obtain ⟨rt,ok⟩ := step (F R) h
    refine ⟨⟨rt.1,ok⟩,?_⟩
    intro x ex
    exact branch_advance w two hk prod x _ _ (start x ex) rt
  intro R S r s
  exact (test (F R) (F S) (all R r).1 (all S s).1).trans (inj R S r s)

#print axioms branch_iterate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
