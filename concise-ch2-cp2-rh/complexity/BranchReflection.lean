import BranchFixed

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

/-- Conjugation commutes with the powers generated in the solution. -/
theorem branch_star_power (w : rw_marked Q e o f M D P)
    (ab : am_star Q e o a b) (ax : rpow_at Q e o a d x) :
    ∃ y, am_star Q e o x y ∧ rpow_at Q e o b d y := by
  have hb := am_star_axis w (am_star_rev w ab)
  refine rpow_induct ax (fun m u => ∃ y, am_star Q e o u y ∧ rpow_at Q e o b m y) ?_ ?_
  · exact fun _ _ z h => ⟨e,am_star_move w am_star_one (am_rev h) am_refl,
      rpow_null hb z am_refl⟩
  intro _ _ _ _ _ ih step prod
  obtain ⟨v,uv,bv⟩ := ih
  obtain ⟨y,vy,_⟩ := am_total w hb v
  exact ⟨y,ac_star_product w ab uv prod vy,rpow_succ bv step vy⟩

/-- Exchanging the tests sends a verified table to precisely the stage
    above the adjoint input. -/
theorem branch_stage_transpose (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let stage := fun d x (T : X → X → Prop) =>
      SameViews Q T ∧ ∃ a, (∀ i, T e i ↔ Q a i) ∧ rpow_at Q e o a d x
    ∀ d x T, stage d x T → ∀ y, stage d y (fun i j => T j i) ↔ am_star Q e o x y := by
  intro stage
  rintro d x T ⟨r,a,ea,ax⟩ y
  obtain ⟨b,_,ab,_⟩ := am_star_total w (branch_action w ee r ea).1
  obtain ⟨s,eb⟩ := branch_transpose w r ea ab
  obtain ⟨z,xz,bz⟩ := branch_star_power w ab ax
  constructor
  · rintro ⟨_,c,ec,cy⟩
    have bc : SameRow Q b c := fun i => (eb i).symm.trans (ec i)
    exact am_star_move w xz am_refl (rpow_congr w bz cy bc am_refl)
  exact fun xy => ⟨s,b,eb,rpow_move w bz am_refl am_refl (am_star_congr w xz xy am_refl)⟩

/-- At every positive depth, transpose closure, existence of a fixed
    table and the ability to select by a contact have exact input tests.
    The stage is inhabited before any of those tests are imposed. -/
theorem branch_reflection (w : rw_marked Q e o f M D P) (ee : Q e e)
    (supply : ∀ x, Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ i, Contact.A Q e i →
        (S x i ↔ ReadThrough Q T (ReadThrough Q S T) e i)) :
    let stage := fun d x (T : X → X → Prop) =>
      SameViews Q T ∧ ∃ a, (∀ i, T e i ↔ Q a i) ∧ rpow_at Q e o a d x
    let fixed := fun T : X → X → Prop => ∀ i j, T i j ↔ T j i
    let hit := fun T : X → X → Prop => ∃ z, T z z
    (∀ d x T, stage d x T → ∀ y, stage d y (fun i j => T j i) ↔ am_star Q e o x y) ∧
    ∀ R, SameViews Q R → ∃ x, (∀ i, R e i ↔ Q x i) ∧
      (fixed R ↔ am_star Q e o x x) ∧ (hit R ↔ ro_real_square Q e o x) ∧
      ∀ t, IntrinsicSum Q e e t → ∀ n, rc_count Q e o n →
        ∃ j m, IntrinsicSum Q n e j ∧ rpow_at Q e o t j m ∧
          (∃ T, stage m x T) ∧
          (∀ T, stage m x T → (stage m x (fun i k => T k i) ↔ fixed R)) ∧
          ((∃ T, stage m x T ∧ fixed T) ↔ hit R) ∧
          (fixed R →
            ((∃ A : (X → X → Prop) → Prop,
              (∀ T U, (∀ i k, T i k ↔ U k i) → (A T ↔ A U)) ∧
              ∃ T, stage m x T ∧ A T ∧
                ∀ U, stage m x U → A U → ∀ i k, T i k ↔ U i k) ↔ hit R)) ∧
          (hit R →
            ∃ S T, stage m x S ∧ stage m x T ∧ fixed S ∧ fixed T ∧ hit S ∧ ¬ hit T ∧
              ¬ (∀ i j, S i j ↔ T i j) ∧
              ∀ V, stage m x V →
                (fixed V ↔ (∀ i j, S i j ↔ V i j) ∨ (∀ i j, T i j ↔ V i j)) ∧
                (hit V ↔ ∀ i j, S i j ↔ V i j)) := by
  intro stage fixed hit
  refine ⟨branch_stage_transpose w ee,?_⟩
  intro R r
  obtain ⟨x,ex,_⟩ := branch_scale w r
  obtain ⟨ax,live,_⟩ := branch_action w ee r ex
  have sym := branch_symmetric w ee r ex
  have good := branch_hit w ee r ex
  refine ⟨x,ex,sym,good,?_⟩
  intro t two n hn
  have ht := an_sum_axis w am_unit am_unit two
  obtain ⟨j,next⟩ := (an_group w).reversible.toProbeSum.total n e
  obtain ⟨d,_,prev,_⟩ := rpow_total w ht hn
  obtain ⟨m,prod,_⟩ := am_total w ht d
  have power := rpow_succ prev next prod
  have dd := ad_right w (an_group w) two am_one_left am_one_left prod
  have hd := (branch_count w two prev).1
  have someTable := (branch_path w ee two supply).2 j m power x (frame_direction.mpr ax)
    (fun z => live ((am_is_zero w).mp z))
  obtain ⟨existsTest,pair⟩ := branch_fixed w ee two power hd dd live
  have flip (T : X → X → Prop) (h : stage m x T) :
      stage m x (fun i k => T k i) ↔ fixed R :=
    (branch_stage_transpose w ee m x T h x).trans sym.symm
  refine ⟨j,m,next,power,someTable,flip,existsTest.trans good.symm,?_,fun h => pair (good.mp h)⟩
  intro fixedR
  constructor
  · rintro ⟨A,inv,T,pass,yes,only⟩
    have tr := (flip T pass).mpr fixedR
    have chosen := (inv T (fun i k => T k i) (fun _ _ => Iff.rfl)).mp yes
    exact good.mpr (existsTest.mp ⟨T,pass,only _ tr chosen⟩)
  intro h
  obtain ⟨S,_,pass,_,_,_,yes,_,_,compare⟩ := pair (good.mp h)
  refine ⟨hit,?_,S,pass,yes,fun U p => (compare U p).2.mp⟩
  intro T U rev
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨z,(rev z z).mp hz⟩
  rintro ⟨z,hz⟩
  exact ⟨z,(rev z z).mpr hz⟩

#print axioms branch_star_power
#print axioms branch_stage_transpose
#print axioms branch_reflection
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
