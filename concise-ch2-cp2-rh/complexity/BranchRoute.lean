import BranchIterate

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

/-- Apply one initial construction, then exactly n uses of the common
    operation. One and the same iterate works for every input and
    both initial orientations. The initial distinction survives exactly. -/
theorem branch_route (w : rw_marked Q e o f M D P) (ee : Q e e)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x) :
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
    let build := fun I R u v => ∃ i, row I i ∧ run i R u v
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
    ∀ t, IntrinsicSum Q e e t → ∀ n, rc_count Q e o n →
      ∃ j m, IntrinsicSum Q n e j ∧ rpow_at Q e o t j m ∧
        ∃ F : (X → X → Prop) → X → X → Prop, trace F n ∧
          (∀ I, root (Links K) I → ∀ R, SameViews Q R →
            safe (F (build I R)) ∧ ∀ x, row R x → stage m x (F (build I R))) ∧
          (∀ I J, root (Links K) I → root (Links K) J → ∀ R S,
            SameViews Q R → SameViews Q S → (∀ u v, R u v ↔ S u v) →
            ((∀ u v, F (build I R) u v ↔ F (build J S) u v) ↔
              (∀ u v, I u v ↔ J u v) ∨ good R)) := by
  intro root fixed hit good row compute run build next safe stage trace turn t two n hn
  have ht := an_sum_axis w am_unit am_unit two
  obtain ⟨d,_,power,_⟩ := rpow_total w ht hn
  obtain ⟨j,nj⟩ := (an_group w).reversible.toProbeSum.total n e
  obtain ⟨m,prod,_⟩ := am_total w ht d
  have dd := ad_right w (an_group w) two am_one_left am_one_left prod
  obtain ⟨_,F,path,go,inj⟩ := branch_iterate w ee face two power turn
  have start {I R : X → X → Prop} (hI : root (Links K) I) (r : SameViews Q R) :
      safe (build I R) := by
    obtain ⟨p,g,_⟩ := branch_build w ee face I hI R r
    exact ⟨p.1,g⟩
  refine ⟨j,m,nj,rpow_succ power nj prod,F,path,?_,?_⟩
  · intro I hI R r
    obtain ⟨ok,applyF⟩ := go _ (start hI r)
    refine ⟨ok,?_⟩
    intro x ex
    obtain ⟨p,_,_⟩ := branch_build w ee face I hI R r
    obtain ⟨a,ea,_⟩ := branch_scale w p.1
    have aa := (branch_root_scale w ee r ex p.1 ea).mp p.2
    obtain ⟨s,b,eb,ba⟩ := applyF a ea
    exact ⟨s,b,eb,rpow_add w ba ba dd aa⟩
  intro I J hI hJ R S r s rs
  exact (inj _ _ (start hI r) (start hJ s)).trans (branch_agree w ee face I J hI hJ R S r s rs)

#print axioms branch_route
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
