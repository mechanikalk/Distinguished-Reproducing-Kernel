import BMvCells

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
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- The signed reading uses the surviving count. One can exchange the
    marks at every endpoint even when their position sums differ. -/
theorem bmv_exchange (w : rw_marked Q e o f M D P)
    (left : BARead Q e o A B p F c r) (right : BARead Q e o A B p I b v)
    (cb : SameRow Q c b) :
    BMvRead Q e o A B p i F G n u ↔ BMvRead Q e o A B p i I G n u := by
  constructor
  · rintro ⟨a,_,d,j,x,y,z,old,ai,rest⟩
    have ab := am_trans (ba_single w old left).1 cb
    exact ⟨b,v,d,j,x,y,z,right,(ag_rows w ab am_refl am_refl).mp ai,rest⟩
  · rintro ⟨a,_,d,j,x,y,z,old,ai,rest⟩
    have ac := am_trans (ba_single w old right).1 (am_rev cb)
    exact ⟨c,r,d,j,x,y,z,left,(ag_rows w ac am_refl am_refl).mp ai,rest⟩

/-- At the endpoint p the first stride contributes exactly one. A
    common signed output there already forces equal surviving counts. -/
theorem bmv_identify (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (unit : G e e) (hp : CountPrime Q e o p)
    (left : BARead Q e o A B p F c r) (right : BARead Q e o A B p I b v)
    (first : BMvRead Q e o A B p i F G p u) (other : BMvRead Q e o A B p i I G p u) :
    SameRow Q c b := by
  obtain ⟨c₁,_,d,a,x,y,z,read,ci,da,tx,sy,tz,_,_,_,pz,ay,xl,ur⟩ := first
  obtain ⟨b₁,_,d₁,a₁,x₁,y₁,z₁,also,bi,da',tx',sy',tz',_,_,_,pz',ay',xl',ur'⟩ := other
  have grp := an_group w
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  have op : Smaller Q e o o p := ⟨p,hp.1,hp.2.1,(zero p).1⟩
  have stride := bk_stride w data hp.1 hp.2.1
  have twice := bk_stride w stride hp.1 hp.2.1
  have xx := (bo_sum_data w (bo_sum_data w data)).2.2 p p x x₁ hp.1 hp.2.1 am_refl tx tx'
  have zz := (bo_sum_data w (bo_sum_data w twice)).2.2 p p z z₁ hp.1 hp.2.1 am_refl tz tz'
  have ll := am_congr w pz pz' am_refl zz
  have ss := grp.single ((ag_rows w xx ll am_refl).mp xl) xl'
  have rr := grp.cancel ur ur' ss
  have atP : ∀ l, BKAt Q e o G p p l → IntrinsicSum Q o e l :=
    fun _ => bk_single w data unit hp.1 hp.2.1 (rc_null am_refl) op (zero p).2
  have ye := grp.single (atP y sy) (zero e).1
  have ye' := grp.single (atP y₁ sy') (zero e).1
  have ra := am_congr w ay (am_one_right w (ad_axis w ay)) am_refl ye
  have ra' := am_congr w ay' (am_one_right w (ad_axis w ay')) am_refl ye'
  have aa := am_trans (am_rev ra) (am_trans rr ra')
  have dd := grp.cancel (an_swap w ((ag_rows w am_refl aa am_refl).mp da))
    (an_swap w da') am_refl
  have counts := grp.cancel (an_swap w ci) (an_swap w bi) dd
  exact am_trans (ba_single w left read).1 (am_trans counts (ba_single w also right).1)

#print axioms bmv_exchange
#print axioms bmv_identify
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
