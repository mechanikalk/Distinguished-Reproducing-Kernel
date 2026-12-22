import OPNestLandau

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

/-- The same residual row occurs at H distinct prime marks. -/
def OPNestEcho (Q : X → X → Prop) (e o d b H p q : X) : Prop :=
  OPNestRead Q e o d b p q ∧
    ∃ R v, OPRowProduct Q e o R H v ∧ ∀ r, R r → OPNestRead Q e o d b r q

/-- The product of old marks can be used as a new cutoff. -/
theorem op_nest_fresh {H : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hb : rc_count Q e o b) (hH : rc_count Q e o H) (nH : ¬ SameRow Q H o)
    (hu : rc_count Q e o u) :
    ∃ p q, OPNestEcho Q e o d b H p q ∧ Smaller Q e o u p ∧
      ∀ y, rc_count Q e o y → CountDvd Q e o y q → Within Q e o y u → SameRow Q y e := by
  obtain ⟨c,bu⟩ := (an_group w).reversible.toProbeSum.total b u
  have hc := count_add w hb hu bu
  have uc : Within Q e o u c := ⟨b,hb,an_swap w bu⟩
  obtain ⟨_,Z,_,_,hZ,_,scan⟩ := op_many_family w two three four hc hH nH
  obtain ⟨k,U,v,_,dk,_,_,_,uv,q,S,V,band,prod,_,excludeSmall,all⟩ :=
    scan Z hZ ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩
  have read : ∀ p, S p → OPNestRead Q e o d b p q ∧ Smaller Q e o u p := by
    intro p sp
    obtain ⟨hp,vp,j,x,a,n,jk,dj,cx,xx,ae,pq⟩ := all p sp
    have hd := rc_succ (count_one w) two
    have hx := count_mul w hd jk.1 dj
    have xp := op_limit_strict w hx hp.1 (within_trans w (op_within_mul w hd jk.2.2 dj dk) uv) vp
    obtain ⟨g,hg,_,ug⟩ := op_limit_strict w hu hx uc cx
    exact ⟨⟨hp,band.1,x,a,n,hx,op_limit_strict w hb hx ⟨u,hu,bu⟩ cx,⟨j,jk.1,dj⟩,xp,xx,ae,pq⟩,
      op_limit_strict w hu hp.1 ⟨g,hg,ug⟩ xp⟩
  obtain ⟨p,sp⟩ := op_crowd_row prod nH
  exact ⟨p,q,⟨(read p sp).1,S,V,prod,fun r sr => (read r sr).1⟩,(read p sp).2,
    fun y hy yq yu => excludeSmall y hy yq (within_trans w yu uc)⟩

#print axioms OPNestEcho
#print axioms op_nest_fresh
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
