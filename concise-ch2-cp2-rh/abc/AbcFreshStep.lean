import AbcChainLaws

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

variable {E N U B C V : X}

/-- The new factor is read at a single height. No condition on the
    radical, on prime multiplicities or on a previous estimate. -/
def AbcFresh (Q : X → X → Prop) (e o d N i t : X) : Prop :=
  rc_count Q e o t ∧ ∃ u c l, rpow_at Q e o d i u ∧ rpow_at Q e o N u c ∧
    IntrinsicSum Q c e l ∧ am_mul Q e o d t l

theorem abc_fresh_unique (w : rw_marked Q e o f M D P)
    (nd : ¬ SameRow Q d o) (left : AbcFresh Q e o d N i t)
    (right : AbcFresh Q e o d N j s) (ij : SameRow Q i j) : SameRow Q t s := by
  obtain ⟨_,_,_,_,du,nc,cl,dt⟩ := left
  obtain ⟨_,_,_,_,du',nc',cl',ds⟩ := right
  have cc := rpow_congr w nc nc' am_refl (rpow_congr w du du' am_refl ij)
  exact (am_cancel w nd dt ds).mpr
    ((an_group w).single ((ag_rows w cc am_refl am_refl).mp cl) cl')

/-- Compare two consecutive predecessors after removing their known
    factors of two. The remaining quotient is forced by the preceding
    height. It is coprime even to the full preceding predecessor. -/
theorem abc_fresh_step (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (dd : am_mul Q e o d d h)
    (hE : rc_count Q e o E) (nE : ¬ SameRow Q E o) (hN : rc_count Q e o N)
    (part : AbcOddPart Q e o d E N i u b c v) (even : CountDvd Q e o h b)
    (ij : IntrinsicSum Q i e j) (next : AbcOddPart Q e o d E N j U B C V) :
    ∃ t, AbcFresh Q e o d N i t ∧ (¬ SameRow Q t o) ∧ (¬ SameRow Q t e) ∧
      CountCoprime Q e o b t ∧ CountCoprime Q e o v t ∧ am_mul Q e o v t V ∧
      am_mul Q e o c c C ∧ Within Q e o t c := by
  obtain ⟨du,nc,hv,nv,_,eb,g,eu,gv⟩ := part
  obtain ⟨dU,nC,_,_,_,eB,G,eU,GV⟩ := next
  have hd := rc_succ (count_one w) two
  have nd := roc_live w (count_one w) two
  have hu := abc_power_count w hd du
  have hg := count_mul w hE hu eu
  have hb := count_mul w hg hv gv
  have nb := aq_live w gv (aq_live w eu nE (abc_power_live w hd nd du)) nv
  have hc := abc_power_count w hN nc
  have uU := (rpow_step w du ij).mp dU
  have cc := (rpow_add_iff w nc nc ((ri_double w two).mp uU)).mp nC
  obtain ⟨l,t,y,ce,dt,ht,nt,ne,cop,bl,ey,_⟩ := abc_odd_step w two dd hb nb eb even cc
  have yB := rc_injective w (an_swap w ey) (an_swap w eB) am_refl
  have gd := am_compose w eu (aq_comm w uU (cd_axis w hu)) eU
  obtain ⟨x,_,vt⟩ := cd_mul w hv ht
  have Gx := aq_quad w gv dt gd vt bl
  have nG := aq_live w eU nE (abc_power_live w hd nd dU)
  have xV := (am_cancel w nG Gx GV).mpr yB
  have vb : CountDvd Q e o v b := ⟨g,hg,aq_comm w gv (cd_axis w hv)⟩
  refine ⟨t,⟨ht,u,c,l,du,nc,ce,dt⟩,nt,ne,cop,
    fun p hp pv => cop p hp (cd_trans w pv vb),am_move w vt am_refl am_refl xV,cc,?_⟩
  obtain ⟨a,_,da⟩ := cd_mul w hd hc
  have la := an_swap w (az_rotate w (an_swap w eb) (an_swap w ce) ((ri_double w two).mp da))
  exact (abc_order w ht hc).resolve_right
    (fun ct => read_no_back w ((abc_dilate w hc ht hd nd da dt).mp ct) ⟨b,hb,la⟩)

#print axioms AbcFresh
#print axioms abc_fresh_unique
#print axioms abc_fresh_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
