import OPColumnOmit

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

/-- Start with the existing column at an arbitrary input. All four
    readings belong to its one nonzero row. Test any immediate
    mark there, without any assumption that it is a first mark. -/
theorem op_column_measures (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hx : rc_count Q e o x) (zx : CountDvd Q e o z x) :
    ∃ n c s t l, OPColumnReturn Q e i x n ∧ rc_count Q e o n ∧ (¬ SameRow Q n o) ∧
      DivisorRead Q e o n c s ∧ CountTotient Q e o n t ∧ CountLength Q e o n l ∧
      CountCoprime Q e o z n ∧
      (CountCover Q e o n ↔ SameRow Q l e) ∧ (CountCover Q e o n ↔ IntrinsicSum Q e e c) ∧
      (CountCover Q e o n ↔ IntrinsicSum Q n e s) ∧ (CountCover Q e o n ↔ IntrinsicSum Q t e n) ∧
      ∀ p A B, pmv_pair Q A B → A e p →
        ImmediateRowImage Q (rc_count Q e o) (RowMoved Q (rc_count Q e o) A) →
        RowMoved Q (rc_count Q e o) A n →
        (¬ RowMoved Q (rc_count Q e o) A z) ∧ (OPColumnReturn Q e i x p ↔ SameRow Q l e) := by
  obtain ⟨n,ret,only⟩ := op_column_exists w hi hx
  obtain ⟨a,ha,xx⟩ := cd_mul w hx hx
  obtain ⟨b,ab⟩ := (an_group w).reversible.toProbeSum.total a e
  have ae := (ag_rows w am_refl am_refl ((op_column_return w hi hx xx ab n).mp ret)).mp ab
  have hn := rc_succ ha ae
  have nn := roc_live w ha ae
  obtain ⟨⟨c,s,t,l,scan,phi,len⟩,all⟩ := count_agreement w n hn nn
  obtain ⟨le,ec,ns,tn⟩ := all c s t l scan phi len
  obtain ⟨cop,miss⟩ := op_column_omit w hx zx xx ae
  refine ⟨n,c,s,t,l,ret,hn,nn,scan,phi,len,cop,le,ec,ns,tn,?_⟩
  intro p A B pair ep imm hit
  have hp := (count_prime_motion w).mpr ⟨A,B,pair,ep,imm⟩
  obtain ⟨q,hq,pq⟩ := (count_image_action w pair ep n).mp hit
  refine ⟨miss p A B pair ep imm hit,?_,?_⟩
  · intro back
    have np := only p back
    exact le.mp ((count_image_prime w hn nn).mp
      ⟨hn,nn,fun ne => hp.2.2.1 (am_trans (am_rev np) ne),
       fun u v hu hv uv => hp.2.2.2 u v hu hv (am_move w uv am_refl am_refl np)⟩)
  intro one
  have prime := (count_image_prime w hn nn).mpr (le.mpr one)
  have qe := (prime.2.2.2 p q hp.1 hq pq).resolve_left hp.2.2.1
  exact (op_column_return w hi hx xx ae p).mpr
    (am_congr w pq (am_one_right w (cd_axis w hp.1)) am_refl qe)

#print axioms op_column_measures
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
