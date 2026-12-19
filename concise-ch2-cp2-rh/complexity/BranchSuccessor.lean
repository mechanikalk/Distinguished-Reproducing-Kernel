import BranchDirect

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

/-- A shared witness reproduces the same parent, even when the two
    presentations of the witness use different names. -/
theorem branch_parent (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let root := fun (R T : X → X → Prop) =>
      SameViews Q T ∧ ∀ i j, ReadThrough Q T T i j ↔ R i j
    ∀ R S A B, SameViews Q R → SameViews Q S → root R A → root S B →
      (∀ u v, A u v ↔ B u v) → ∀ u v, R u v ↔ S u v := by
  intro root R S A B r s a b ab
  obtain ⟨x,ex,_⟩ := branch_scale w r
  obtain ⟨y,ey,_⟩ := branch_scale w s
  obtain ⟨p,ep,_⟩ := branch_scale w a.1
  obtain ⟨q,eq,_⟩ := branch_scale w b.1
  have pp := (branch_root_scale w ee r ex a.1 ep).mp a.2
  have qq := (branch_root_scale w ee s ey b.1 eq).mp b.2
  have pq := (branch_same_scale w a.1 b.1 ep eq).mp ab
  exact (branch_same_scale w r s ex ey).mpr (am_congr w pp qq pq pq)

/-- Once the orientation is erased, the next table can still be used
    as an input, and distinct inputs cannot merge. -/
theorem branch_successor (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let next := run o
    let safe := fun R => SameViews Q R ∧ good R
    (∃ I, root (Links K) I) →
    (∀ R, safe R → root R (next R) ∧ good (next R)) ∧
    (∀ R S, safe R → safe S →
      ((∀ u v, next R u v ↔ next S u v) ↔ (∀ u v, R u v ↔ S u v))) := by
  intro root fixed hit good row compute run next safe turn
  let build := fun I R u v => ∃ i, row I i ∧ run i R u v
  obtain ⟨I,hI⟩ := turn
  have same {R : X → X → Prop} (r : safe R) (u v : X) :
      build I R u v ↔ next R u v :=
    ((branch_direct w ee I hI.1 R r.1 u v).trans
      ⟨fun h => h.2,fun cell => ⟨r.2,cell⟩⟩).symm
  have step (R : X → X → Prop) (r : safe R) : root R (next R) ∧ good (next R) := by
    obtain ⟨p,g,_⟩ := branch_build w ee face I hI R r.1
    have s := views_congr p.1 (same r)
    obtain ⟨x,ex,_⟩ := branch_scale w r.1
    obtain ⟨a,ea,_⟩ := branch_scale w p.1
    have out : row (next R) a := fun j => (same r e j).symm.trans (ea j)
    have aa := (branch_root_scale w ee r.1 ex p.1 ea).mp p.2
    refine ⟨⟨s,(branch_root_scale w ee r.1 ex s out).mpr aa⟩,?_⟩
    intro sym
    obtain ⟨z,hz⟩ := g (fun u v => (same r u v).trans ((sym u v).trans (same r v u).symm))
    exact ⟨z,(same r z z).mp hz⟩
  refine ⟨step,?_⟩
  intro R S r s
  refine ⟨branch_parent w ee R S _ _ r.1 s.1 (step R r).1 (step S s).1,?_⟩
  intro rs u v
  have eq := (branch_agree w ee face I I hI hI R S r.1 s.1 rs).mpr (.inr r.2)
  exact (same r u v).symm.trans ((eq u v).trans (same s u v))

#print axioms branch_parent
#print axioms branch_successor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
