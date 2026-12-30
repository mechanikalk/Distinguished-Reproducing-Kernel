import AbcOutputEmpty
import AbcOutputLift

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

/-- At the single output factor z of an exception, the doubled
    comparison supplies every label through W+1 whenever
    (W+1)^(2k+2) ≤ z. Apply the proposed listing bound there. -/
theorem abc_output_root_tail (w : rw_marked Q e o f M D P)
    (root : AbcOutputRoot Q e o) : AbcOutputTail Q e o := by
  intro k hk _
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨d,kk⟩ := plus k k
  obtain ⟨m,dm⟩ := plus d e
  obtain ⟨M',mM⟩ := plus m e
  have hd := count_add w hk hk kk
  have hm := rc_succ hd dm
  have hM := rc_succ hm mM
  obtain ⟨Z,hZ,nZ,cap⟩ := root m M' hm (roc_live w hd dm) mM
  refine ⟨Z,hZ,nZ,?_⟩
  intro a b c n r z l u v point cz kl rl ck ex
  refine (abc_order w cz.1 hZ).resolve_right ?_
  intro Zz
  obtain ⟨W,U,x,hW,wu,UM,xz,bound⟩ := cap z cz.1 Zz
  obtain ⟨hc,nc,_,_,hr,nr,_⟩ := abc_positive w point
  obtain ⟨g,cm,_⟩ := abc_power w hc nc hm
  refine abc_output_fill w (a := a) (b := b) hW wu bound ?_
  intro j hj nj jU
  obtain ⟨i,jM,_⟩ := abc_power w hj nj hM
  have iz := within_trans w (abc_power_mono w hj (rc_succ hW wu) jU jM UM) xz
  obtain ⟨t,ht,jr⟩ := cd_mul w hj hr
  obtain ⟨y,tM,_⟩ := abc_power w ht (aq_live w jr nj nr) hM
  exact ⟨hj,nj,c,n,r,t,y,g,point,cz,jr,tM,cm,
    abc_output_lift w point cz kl kk dm mM rl ck ex hj jM iz jr tM cm⟩

theorem abc_output_root (w : rw_marked Q e o f M D P) :
    AbcUniform Q e o ↔ AbcOutputRoot Q e o :=
  (abc_output_tail w).trans ⟨abc_output_empty w,abc_output_root_tail w⟩

#print axioms abc_output_root_tail
#print axioms abc_output_root
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
