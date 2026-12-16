import ReturnCubicLineData


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.FieldModel Concise.FieldModel.Base
open Concise.FieldModel.Ordered

/-- Run the ordered square-root construction from an arbitrary initial
    floor. Each old code keeps its value under the next embedding. -/
def cu_levels (A : Floor) : Nat → Reader :=
  Nat.rec (motive := fun _ => Reader) ⟨A,fun k => A.L.listing.decode (split k).2⟩
    (fun n S => Concise.FieldModel.Ordered.next S n (both S.A (S.get n)))

def cu_stageStep (A : Floor) (n : Nat) :=
  both (cu_levels A n).A ((cu_levels A n).get n)

def cu_series (A : Floor) : Tower where
  level n := ⟨(cu_levels A n).A.L,(cu_levels A n).get⟩
  emb n := (cu_stageStep A n).map
  home n := by
    cases n with
    | zero =>
      intro x
      change A.L.listing.decode (split (pair 0 (A.L.listing.encode x))).2 = x
      rw [split_pair]
      exact A.L.listing.back x
    | succ n => exact at_home (cu_levels A n) n (cu_stageStep A n)
  past n := at_past (cu_levels A n) n (cu_stageStep A n)
  adjoin n := (cu_stageStep A n).pyth

/-- Transport a representative to any later stage, reflecting its sign. -/
theorem cu_preserve (A : Floor) {n m : Nat} (le : n ≤ m) (a : (cu_series A).At n) :
    ∃ b : (cu_series A).At m,
      (cu_series A).atStage m b = (cu_series A).atStage n a ∧ (Base.pos b ↔ Base.pos a) := by
  induction le with
  | refl => exact ⟨a,rfl,Iff.rfl⟩
  | @step m _ ih =>
    obtain ⟨b,eq,h⟩ := ih
    exact ⟨_,((cu_series A).embed_next m b).trans eq,((cu_stageStep A m).reflects b).trans h⟩

/-- A nonnegative representative need not occur at its own code.
    Compare the two readings in a common stage to transfer its sign. -/
theorem cu_positive_root (A : Floor) (n : Nat) (a : (cu_series A).At n) (h : Base.pos a) :
    ∃ y, (cu_series A).mul y y = (cu_series A).atStage n a := by
  let T := cu_series A
  let x := T.atStage n a
  let m := T.key x
  let b := T.read m m
  have eq : T.atStage m b = x := T.read_key x (index_le _)
  obtain ⟨u,eu,pu⟩ := cu_preserve A (Nat.le_add_right n m) a
  obtain ⟨v,ev,pv⟩ := cu_preserve A (Nat.le_add_left m n) b
  have uv := T.at_inj (n+m) (eu.trans (ev.trans eq).symm)
  have hb : Base.pos b := pv.mp (uv ▸ pu.mpr h)
  obtain ⟨y,hy⟩ := (cu_stageStep A m).root hb
  exact ⟨T.atStage (m+1) y,(T.at_mul _ _ _).trans
    ((congrArg (T.atStage _) hy).trans ((T.embed_next m b).trans eq))⟩

theorem cu_signs (A : Floor) (x : (cu_series A).Limit) :
    (∃ y, (cu_series A).mul y y = x) ∨
      (∃ y, (cu_series A).mul y y = (cu_series A).neg x) := by
  obtain ⟨n,a,rfl⟩ := (cu_series A).represent x
  rw [(cu_series A).at_neg]
  exact ((cu_levels A n).A.order.total a).imp
    (cu_positive_root A n a) (cu_positive_root A n (-a))

/-- The initial cubic root survives every extension because the
    embedding of the initial stage preserves multiplication and one. -/
theorem cu_cube_into (A : Floor) (root : ∃ x : A.L.F, x*x*x = Base.one + Base.one) :
    let T := cu_series A
    ∃ x, T.mul (T.mul x x) x = T.add T.one T.one := by
  intro T
  obtain ⟨a,h⟩ := root
  refine ⟨T.atStage 0 a,?_⟩
  rw [T.at_mul,T.at_mul,T.one_at 0,T.at_add]
  exact congrArg (T.atStage 0) h

/-- Closing the given field under nonnegative square roots produces
    two returning kernel pairs separated by the doubled unit. -/
theorem cu_closure (A : Floor) (root : ∃ x : A.L.F, x*x*x = Base.one + Base.one) :
    ∃ (X Y : Type) (Q : X → X → Prop) (R : Y → Y → Prop) (e : X) (E : Y)
      (K L : X → X → X → Prop) (C D' : Y → Y → Y → Prop),
      rf_solution Q e K L ∧ rf_solution R E C D' ∧ ¬ cb_target K e ∧ cb_target C E ∧
      ∀ G : X → Y → Prop, (∀ x, ∃ y, G x y) → (∀ y, ∃ x, G x y) →
        (¬ ir_carry G K C) ∧ (¬ ir_carry G L D') :=
  @cb_distinct (cu_series A).Limit (cu_series A).model (fun _ => rfl)
    (cu_signs A) (cu_cube_into A root)

#print axioms cu_levels
#print axioms cu_stageStep
#print axioms cu_series
#print axioms cu_preserve
#print axioms cu_positive_root
#print axioms cu_signs
#print axioms cu_cube_into
#print axioms cu_closure
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
