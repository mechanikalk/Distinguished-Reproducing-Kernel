import OPForkFirst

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


/-- Every least prime divisor comes from the norm at an actual
    marked input. The even input excludes two. -/
theorem op_fork_factor {S : X → Prop} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hit : OPContactFactor Q e o d b S c) :
    CountPrime Q e o c ∧ (¬ CountDvd Q e o d c) ∧ TurnRoot Q e o c := by
  obtain ⟨hc,p,q,_,⟨hp,hq,x,a,n,hx,_,dx,_,xx,ae,pq⟩,cq,_⟩ := hit
  have cn := cd_trans w cq (show CountDvd Q e o q n from ⟨p,hp.1,aq_comm w pq (cd_axis w hq)⟩)
  refine ⟨hc,?_,x,a,n,hx,xx,ae,cn⟩
  intro dc
  have de := (op_column_omit w hx dx xx ae).1 d (rc_succ (count_one w) two)
    (cd_self w (rc_succ (count_one w) two)) (cd_trans w dc cn)
  exact am_one_live w (rc_injective w two ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 de)

/-- A nonempty family of least factors gives an odd nonunit.
    Count all roots and the even ones separately. -/
theorem op_fork_factors {S B : X → Prop} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (prod : OPRowProduct Q e o B h m)
    (all : ∀ c, B c → OPContactFactor Q e o d b S c)
    (je : IntrinsicSum Q j e h) (hj : rc_count Q e o j)
    (pow : rpow_at Q e o d h k) (prev : rpow_at Q e o d j i) :
    (¬ SameRow Q m e) ∧ (¬ CountDvd Q e o d m) ∧
    ∃ u v, OPRowProduct Q e o (OPForkRoot Q e o m) k u ∧
      OPRowProduct Q e o (fun x => OPForkRoot Q e o m x ∧ CountDvd Q e o d x) i v := by
  have one := count_one w
  have pd : CountPrime Q e o d := ⟨rc_succ one two,roc_live w one two,fun de => am_one_live w
    (rc_injective w two ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 de),
    fun _ _ ha hb ab => factor_two w ha hb two ab⟩
  have marks := fun c bc => op_fork_factor w two (all c bc)
  have odd := op_crowd_miss w prod pd (fun c bc => ⟨(marks c bc).1,
    fun eq => (marks c bc).2.1 (cd_move w (cd_self w pd.1) am_refl (am_rev eq))⟩)
  obtain ⟨p,bp⟩ := op_crowd_row prod (roc_live w hj je)
  have ne : ¬ SameRow Q m e := by
    intro me
    obtain ⟨r,hr,pr⟩ := cd_move w (op_delete_divides w prod p bp) am_refl me
    exact (marks p bp).1.2.2.1 (factor_one w (marks p bp).1.1 hr pr).1
  obtain ⟨u,roots⟩ := op_fork_count w two prod marks pow
  obtain ⟨v,even⟩ := op_fork_even w two (op_row_counts w prod).2 ne odd roots je pow prev
  exact ⟨ne,odd,u,v,roots,even⟩

#print axioms op_fork_factor
#print axioms op_fork_factors
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
