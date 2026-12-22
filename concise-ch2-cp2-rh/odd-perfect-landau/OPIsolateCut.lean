import OPIsolateHalves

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


/-- In the large power case replace u,v by u(p−1),vp. The first
    coefficient gains a factor two. The remaining reading cannot
    equal it, even though the induction forces equality. -/
theorem op_isolate_cut {B C T H I E S F L c' : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e c') (four : IntrinsicSum Q c' e l)
    (hB : rc_count Q e o B) (be : IntrinsicSum Q B e C)
    (bf : am_mul Q e o B T F) (bound : OPIsolate Q e o d l k F H)
    (hh : IntrinsicSum Q H H I) (it : am_mul Q e o I T E) (el : Within Q e o E L)
    (ic : am_mul Q e o I C S) (sa : Within Q e o S a)
    (hL : rc_count Q e o L) (nL : ¬ SameRow Q L o)
    (test : OPIsolateAt Q e o d l B L n s)
    (hp : CountPrime Q e o p) (op' : ¬ CountDvd Q e o d p) (pt : Within Q e o p T)
    (pow : rpow_at Q e o p q a) (first : DivisorRead Q e o a i b)
    (rest : DivisorRead Q e o m j t) (am : am_mul Q e o a m n) (bt : am_mul Q e o b t s)
    (odd : ¬ CountDvd Q e o d m) (few : OPFew Q e o m k) : False := by
  obtain ⟨u,v,r,z,g,y,hu,ub,du,hv,nv,un,vs,miss,hg,rg,lg,yn,_⟩ := test
  obtain ⟨h,hh',he⟩ := (rc_cases hp.1).resolve_left hp.2.1
  have ht' := within_trans w (show Within Q e o h p from ⟨e,count_one w,he⟩) pt
  obtain ⟨hm,_,ht⟩ := count_read_counts w rest.2
  have ha := (count_read_counts w first.2).1
  obtain ⟨U,V,R,Z,G,A,J,W,uh,vp,lu,um,vt,no,hG,rG,ag,hg',vw,jw⟩ :=
    op_isolate_factor w two three four hp op' pow first hm ht am bt hu du hv nv un vs miss hg rg hh' he
  obtain ⟨Y,_,cm⟩ := cd_mul w (rc_succ hB be) hm
  have gn := op_limit_strict w hg (count_mul w ha hm am) (op_isolate_gap w hL nL hg lg) yn
  obtain ⟨i',hi',_,gi⟩ := gn
  have wy := op_isolate_remainder w hB be first hm ht am bt ub hv un vs rg ⟨i',hi',gi⟩ vw cm
  obtain ⟨x,_,hx⟩ := cd_mul w bound.1 hG
  have xm := op_isolate_scale w bound.1 hh it el (rc_succ hB be) ic sa ha hm am hh' ht' hg lg yn
    hG ag hg' (count_mul w hv ht vw) jw cm wy hx
  have next : OPIsolateAt Q e o d l F H m t :=
    ⟨U,V,R,Z,G,x,count_mul w hu hh' uh,op_mul_limits w hB hh' ub ht' uh bf,
      cd_trans w du ⟨h,hh',uh⟩,count_mul w hv hp.1 vp,aq_live w vp nv hp.2.1,
      um,vt,no,hG,rG,hx,xm,.inr lu⟩
  exact op_isolate_high w bound.1 hm lu um no hG rG hx xm (bound.2.2 m j t rest odd few next)

#print axioms op_isolate_cut
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
