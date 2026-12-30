import BTNext
import BTZero

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {g h A B E F G H J N R S T U V W Y Z : X}

/-- Rotate one coordinate and leave the other fixed. No point
    test or count total is part of the step. -/
def BTAction (Q : X → X → Prop) (e o p h t s : X) : Prop :=
  ∃ x y z, BQCell Q e o p t x y ∧ BQCell Q e o p s z y ∧
    Smaller Q e o y p ∧ BTNext Q e o p h x z

theorem bt_single (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (grid : BQGrid Q e o p m)
    (tu : SameRow Q t u) (first : BTAction Q e o p h t s)
    (other : BTAction Q e o p h u v) : SameRow Q s v := by
  obtain ⟨x,y,z,tx,sz,yp,xz⟩ := first
  obtain ⟨b,c,d,ub,vd,_,bd⟩ := other
  obtain ⟨xb,yc⟩ := bq_cell_unique w hp.1 tx ub tu
  obtain ⟨_,_,hy,hz,zp,_⟩ := id sz
  obtain ⟨_,_,_,_,dp,_⟩ := id vd
  have zd := bt_next w hp xz bd xb zp dp
  obtain ⟨_,_,_,_,_,key⟩ := grid.2 z y hz hy zp yp
  exact am_trans (am_rev (key s z y am_refl am_refl sz)) (key v d c zd yc vd)

/-- Each hit off the zero abscissa belongs to a three-cycle
    inside the original grid. -/
theorem bt_off (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (hp : CountPrime Q e o p) (spin : BTSpin Q e o p h)
    (hc : rc_count Q e o c) (grid : BQGrid Q e o p m)
    (read : CountRead Q e o (fun t => BQHit Q e o p c t ∧ ¬ BTZero Q e o p t) m a s) :
    CountDvd Q e o q a := by
  refine bt_three (V:=BTAction Q e o p h) w two en read ?_
    (fun _ _ _ _ _ _ => bt_single w hp grid) ?_
  · exact fun _ _ h xy => ⟨bq_hit_move w h.1 xy,fun z => h.2 (bt_zero_move w z (am_rev xy))⟩
  rintro t ⟨ht,nt,tm,yes,off⟩
  obtain ⟨x,y,hx,hy,xp,yp,tx,_⟩ := grid.1 t ht nt tm
  have nx := fun xo => off ⟨x,y,tx,xo⟩
  obtain ⟨u,v,hu,hv,up,vp,nu,nv,xu,xv,uv,step,next',back⟩ := bt_cube w hp spin hx xp nx
  obtain ⟨l,hl,nl,lm,lu,_⟩ := grid.2 u y hu hy up yp
  obtain ⟨k,hk,nk,km,kv,_⟩ := grid.2 v y hv hy vp yp
  have pt := (bq_hit w hp.1 tx).mp yes
  have other := bt_preserve w hp spin hc hx hu step pt
  have last := bt_preserve w hp spin hc hu hv next' other
  refine ⟨l,k,⟨hl,nl,lm,(bq_hit w hp.1 lu).mpr other,?_⟩,
    ⟨hk,nk,km,(bq_hit w hp.1 kv).mpr last,?_⟩,
    fun tl => xu (bq_cell_unique w hp.1 tx lu tl).1,
    fun tk => xv (bq_cell_unique w hp.1 tx kv tk).1,
    fun lk => uv (bq_cell_unique w hp.1 lu kv lk).1,
    ⟨x,y,u,tx,lu,yp,step⟩,⟨u,y,v,lu,kv,yp,next'⟩,⟨v,y,x,kv,tx,yp,back⟩⟩
  · rintro ⟨_,_,cell,zo⟩
    exact nu (am_trans (bq_cell_unique w hp.1 lu cell am_refl).1 zo)
  rintro ⟨_,_,cell,zo⟩
  exact nv (am_trans (bq_cell_unique w hp.1 kv cell am_refl).1 zo)

#print axioms BTAction
#print axioms bt_single
#print axioms bt_off
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
