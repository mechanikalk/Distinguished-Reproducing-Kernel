import BranchSupport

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

variable {m : X}

/-- Any square root of a passing table passes the doubled test. -/
theorem branch_advance (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e t)
    (hd : rc_count Q e o d) (prod : am_mul Q e o t d m) :
    let stage := fun d x (T : X → X → Prop) =>
      SameViews Q T ∧ ∃ a, (∀ i, T e i ↔ Q a i) ∧ rpow_at Q e o a d x
    let root := fun (R T : X → X → Prop) =>
      SameViews Q T ∧ ∀ i j, ReadThrough Q T T i j ↔ R i j
    ∀ x R T, stage d x R → root R T → stage m x T := by
  intro stage root
  rintro x R T ⟨r,a,ea,ax⟩ ⟨s,eq⟩
  have dd := ad_right w (an_group w) two am_one_left am_one_left prod
  exact ((branch_feedback w two).2.2 d m hd dd x T).mpr
    ⟨s,views_product w.1 s s,a,fun i => (eq e i).trans (ea i),ax⟩

/-- A family that can continue symmetrically must contain, at every
    depth, a witness agreeing with every passing table with a contact. -/
theorem branch_family (w : rw_marked Q e o f M D P) (ee : Q e e)
    (two : IntrinsicSum Q e e t) (power : rpow_at Q e o t n d) :
    let stage := fun d x (T : X → X → Prop) =>
      SameViews Q T ∧ ∃ a, (∀ i, T e i ↔ Q a i) ∧ rpow_at Q e o a d x
    let root := fun (R T : X → X → Prop) =>
      SameViews Q T ∧ ∀ i j, ReadThrough Q T T i j ↔ R i j
    let fixed := fun T : X → X → Prop => ∀ i j, T i j ↔ T j i
    let hit := fun T : X → X → Prop => ∃ z, T z z
    let closed := fun C : (X → X → Prop) → Prop =>
      ∀ R, C R → SameViews Q R ∧ fixed R ∧ ∃ T, C T ∧ root R T
    let Dg := fun R => SameViews Q R ∧ hit R
    ∀ C, closed C → ∀ R, C R → ∀ x, (∀ i, R e i ↔ Q x i) →
      ∃ T, C T ∧ stage d x T ∧ Dg T ∧
        ∀ U, stage d x U → (hit U ↔ ∀ i j, T i j ↔ U i j) := by
  intro stage root fixed hit closed Dg C cl R cr x ex
  have all := (branch_support w ee).2.2.1
  have here : ∃ T, C T ∧ stage d x T := by
    refine rpow_induct power (fun _ m => ∃ T, C T ∧ stage m x T) ?_ ?_
    · intro _ m _ me
      have r := (cl _ cr).1
      have ax := (branch_action w ee r ex).1
      exact ⟨R,cr,r,x,ex,rpow_move w (rpow_one w ax) am_refl (am_rev me) am_refl⟩
    intro _ _ _ _ prev ih _ prod
    obtain ⟨T,ct,pass⟩ := ih
    obtain ⟨U,cu,rootU⟩ := (cl _ ct).2.2
    exact ⟨U,cu,branch_advance w two (branch_count w two prev).1 prod x T U pass rootU⟩
  obtain ⟨T,ct,h⟩ := here
  have dt := (all T).mpr ⟨C,cl,ct⟩
  refine ⟨T,ct,h,dt,?_⟩
  obtain ⟨s,a,ea,ax⟩ := h
  have pa := (branch_hit w ee s ea).mp dt.2
  rintro U ⟨u,b,eb,bx⟩
  constructor
  · intro h
    have pb := (branch_hit w ee u eb).mp h
    rcases branch_real_pair w two power ax bx (ro_self w pa) (ro_self w pb) with eq|neg
    · exact (branch_same_scale w s u ea eb).mpr eq
    exact ((branch_action w ee s ea).2.1 (ro_proper w pa pb neg).1).elim
  intro eq
  obtain ⟨z,hz⟩ := dt.2
  exact ⟨z,(eq z z).mp hz⟩

/-- At each input admitting a symmetric continuation, take the
    diagonal-contact tables reached at all depths. They form the least
    such family up to table agreement, with exactly one table per depth. -/
theorem branch_minimal (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let stage := fun d x (T : X → X → Prop) =>
      SameViews Q T ∧ ∃ a, (∀ i, T e i ↔ Q a i) ∧ rpow_at Q e o a d x
    let root := fun (R T : X → X → Prop) =>
      SameViews Q T ∧ ∀ i j, ReadThrough Q T T i j ↔ R i j
    let fixed := fun T : X → X → Prop => ∀ i j, T i j ↔ T j i
    let hit := fun T : X → X → Prop => ∃ z, T z z
    let closed := fun C : (X → X → Prop) → Prop =>
      ∀ R, C R → SameViews Q R ∧ fixed R ∧ ∃ T, C T ∧ root R T
    let Dg := fun R => SameViews Q R ∧ hit R
    ∀ t, IntrinsicSum Q e e t → ∀ R, Dg R → ∃ x, (∀ i, R e i ↔ Q x i) ∧
      let reached := fun T => hit T ∧ ∃ n d, rpow_at Q e o t n d ∧ stage d x T
      reached R ∧ closed reached ∧
      (∀ n, rc_count Q e o n → ∃ d T, rpow_at Q e o t n d ∧ reached T ∧ stage d x T ∧
        ∀ U, stage d x U → (hit U ↔ ∀ i j, T i j ↔ U i j)) ∧
      ∀ C, closed C → C R → ∀ T, reached T → ∃ U, C U ∧ ∀ i j, T i j ↔ U i j := by
  intro stage root fixed hit closed Dg t two R dr
  have ht := an_sum_axis w am_unit am_unit two
  have cl := (branch_support w ee).2.1
  obtain ⟨x,ex,_⟩ := branch_scale w dr.1
  refine ⟨x,ex,?_⟩
  intro reached
  have init := ((branch_feedback w two).1 x R).mpr ⟨dr.1,ex⟩
  refine ⟨⟨dr.2,o,e,rpow_zero ht,init⟩,?_,?_,?_⟩
  · rintro T ⟨h,n,d,power,pass⟩
    obtain ⟨r,sym,U,du,step⟩ := cl T ⟨pass.1,h⟩
    obtain ⟨j,next⟩ := (an_group w).reversible.toProbeSum.total n e
    obtain ⟨m,prod,_⟩ := am_total w ht d
    have lift := branch_advance w two (branch_count w two power).1 prod x T U pass step
    exact ⟨r,sym,U,⟨du.2,j,m,rpow_succ power next prod,lift⟩,step⟩
  · intro n hn
    obtain ⟨d,_,power,_⟩ := rpow_total w ht hn
    obtain ⟨T,dt,pass,_,only⟩ := branch_family w ee two power Dg cl R dr x ex
    exact ⟨d,T,power,⟨dt.2,n,d,power,pass⟩,pass,only⟩
  rintro C cl' cr T ⟨h,n,d,power,pass⟩
  obtain ⟨U,cu,_,_,only⟩ := branch_family w ee two power C cl' R cr x ex
  exact ⟨U,cu,fun i j => ((only T pass).mp h i j).symm⟩

#print axioms branch_advance
#print axioms branch_family
#print axioms branch_minimal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
