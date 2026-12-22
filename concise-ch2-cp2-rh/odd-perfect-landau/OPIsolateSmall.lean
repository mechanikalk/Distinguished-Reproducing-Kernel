import OPIsolateTouch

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


/-- If the entire removed power is bounded, absorb its two
    readings exactly. The unscaled excess g stays the same. -/
theorem op_isolate_small {S B L T R Z : X} (w : rw_marked Q e o f M D P)
    (hB : rc_count Q e o B) (hS : rc_count Q e o S)
    (bs : am_mul Q e o B S R) (st : am_mul Q e o S T Z) (zl : Within Q e o Z L)
    (bound : OPIsolate Q e o d l k R T) (test : OPIsolateAt Q e o d l B L n s)
    (first : DivisorRead Q e o a i b) (rest : DivisorRead Q e o m j t)
    (am : am_mul Q e o a m n) (bt : am_mul Q e o b t s)
    (odd : ¬ CountDvd Q e o d m) (few : OPFew Q e o m k)
    (small : Within Q e o a S) : Within Q e o n L := by
  obtain ⟨u,v,r,z,g,y,hu,ub,du,hv,nv,un,vs,miss,hg,rg,lg,yn,alt⟩ := test
  obtain ⟨ha,_,hb⟩ := count_read_counts w first.2
  have hm := (count_read_counts w rest.2).1
  obtain ⟨U,hU,ua⟩ := cd_mul w hu ha
  obtain ⟨V,hV,vb⟩ := cd_mul w hv hb
  obtain ⟨x,hx,tg⟩ := cd_mul w bound.1 hg
  obtain ⟨X',_,sg⟩ := cd_mul w (count_mul w hS bound.1 st) hg
  obtain ⟨q,_,ax⟩ := cd_mul w ha hx
  have sx := op_reassociate w st tg sg
  have xy := op_within_mul w hg zl (aq_comm w sg (cd_axis w hg)) (aq_comm w lg (cd_axis w hg))
  have xm := op_isolate_pull w ha hm hx am ax (op_target_bound w hx small ax sx xy) yn
  have uU : CountDvd Q e o u U := ⟨a,ha,ua⟩
  have ok : OPIsolateAt Q e o d l R T m t :=
    ⟨U,V,r,z,g,x,hU,op_mul_limits w hB ha ub small ua bs,cd_trans w du uU,hV,
      aq_live w vb nv (divisor_prefix_live w ha first.2 first.1).2,
      am_compose w ua am un,am_compose w vb bt vs,miss,hg,rg,tg,xm,
      alt.elim (fun go => .inl go) (fun lu => .inr (cd_trans w lu uU))⟩
  exact within_trans w (op_mul_limits w hS hm small (bound.2.2 m j t rest odd few ok) am st) zl

#print axioms op_isolate_small
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
