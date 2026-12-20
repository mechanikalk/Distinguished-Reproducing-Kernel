import OPPrimeStrict

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Multiply the norms at b+a, b+2a, ..., b+na. No prime or residue
    comparison is used in the construction. -/
def OPBatch (Q : X → X → Prop) (e o a b n u : X) : Prop :=
  ∀ R : X → X → Prop,
    (∀ i v, SameRow Q i o → SameRow Q v e → R i v) →
    (∀ i j k x c s v y, R i v → IntrinsicSum Q i e j →
      am_mul Q e o a j k → IntrinsicSum Q b k x → am_mul Q e o x x c →
      IntrinsicSum Q c e s → am_mul Q e o s v y → R j y) → R n u

theorem op_batch_step (old : OPBatch Q e o a b i v) (ij : IntrinsicSum Q i e j)
    (aj : am_mul Q e o a j k) (bk : IntrinsicSum Q b k x)
    (xx : am_mul Q e o x x c) (ce : IntrinsicSum Q c e s)
    (sv : am_mul Q e o s v y) : OPBatch Q e o a b j y :=
  fun R start step => step i j k x c s v y (old R start step) ij aj bk xx ce sv

theorem op_batch_live (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b) (prod : OPBatch Q e o a b n u) :
    rc_count Q e o n ∧ rc_count Q e o u ∧ ¬ SameRow Q u o := by
  refine prod (fun i v => rc_count Q e o i ∧ rc_count Q e o v ∧ ¬ SameRow Q v o) ?_ ?_
  · exact fun _ _ io ve => ⟨rc_null io,count_move w (count_one w) (am_rev ve),
      fun vo => am_one_live w (am_trans (am_rev ve) vo)⟩
  intro i j k x c s v y prev ij aj bk xx ce sv
  have hj := rc_succ prev.1 ij
  have hx := count_add w hb (count_mul w ha hj aj) bk
  have hc := count_mul w hx hx xx
  exact ⟨hj,count_mul w (rc_succ hc ce) prev.2.1 sv,aq_live w sv (roc_live w hc ce) prev.2.2⟩

theorem op_batch_exists (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b) (hn : rc_count Q e o n) :
    ∃ u, OPBatch Q e o a b n u := by
  refine rc_induct hn (fun i => ∃ v, OPBatch Q e o a b i v) ?_ ?_
  · exact fun i io => ⟨e,fun _ start _ => start i e io am_refl⟩
  rintro i j hi ⟨v,old⟩ ij
  obtain ⟨k,hk,aj⟩ := cd_mul w ha (rc_succ hi ij)
  obtain ⟨x,bk⟩ := (an_group w).reversible.toProbeSum.total b k
  have hx := count_add w hb hk bk
  obtain ⟨c,hc,xx⟩ := cd_mul w hx hx
  obtain ⟨s,ce⟩ := (an_group w).reversible.toProbeSum.total c e
  obtain ⟨y,_,sv⟩ := cd_mul w (rc_succ hc ce) (op_batch_live w ha hb old).2.1
  exact ⟨y,op_batch_step old ij aj bk xx ce sv⟩

theorem op_batch_induct (prod : OPBatch Q e o a b n u) (R : X → X → Prop)
    (base : ∀ i v, SameRow Q i o → SameRow Q v e → R i v)
    (step : ∀ i j k x c s v y, OPBatch Q e o a b i v → R i v → IntrinsicSum Q i e j →
      am_mul Q e o a j k → IntrinsicSum Q b k x → am_mul Q e o x x c →
      IntrinsicSum Q c e s → am_mul Q e o s v y → R j y) : R n u := by
  refine (prod (fun i v => OPBatch Q e o a b i v ∧ R i v) ?_ ?_).2
  · exact fun i v io ve => ⟨fun _ start _ => start i v io ve,base i v io ve⟩
  intro i j k x c s v y prev ij aj bk xx ce sv
  exact ⟨op_batch_step prev.1 ij aj bk xx ce sv,
    step i j k x c s v y prev.1 prev.2 ij aj bk xx ce sv⟩

#print axioms OPBatch
#print axioms op_batch_step
#print axioms op_batch_live
#print axioms op_batch_exists
#print axioms op_batch_induct
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
