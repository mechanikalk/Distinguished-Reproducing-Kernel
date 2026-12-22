import OPTrioLandau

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

/-- If q·b is a power of q dividing v·u, either v already
    carries b, or b splits into a part in v and a power t
    for which the full q·t still divides u. -/
theorem op_share_pure_split (w : rw_marked Q e o f M D P)
    (hq : CountPrime Q e o q) (pow : rpow_at Q e o q h a)
    (hb : rc_count Q e o b) (qb : am_mul Q e o q b a)
    (hv : rc_count Q e o v) (hu : rc_count Q e o u)
    (vu : am_mul Q e o v u z) (az : CountDvd Q e o a z) :
    CountDvd Q e o b v ∨ ∃ g t i y, CountDvd Q e o g v ∧ rpow_at Q e o q i t ∧
      am_mul Q e o g t b ∧ am_mul Q e o q t y ∧ CountDvd Q e o y u := by
  rcases hs_row_cases w v o with vo|nv
  · exact .inl (cd_zero w hb vo)
  obtain ⟨j,pb⟩ := op_local_factor w hq pow hb ⟨q,hq.1,aq_comm w qb (cd_axis w hb)⟩
  obtain ⟨k,g,r,_,pg,hr,_,gr,miss⟩ := op_strip w hq hv nv
  have hg := op_period_power_count w hq.1 pg
  have gv : CountDvd Q e o g v := ⟨r,hr,gr⟩
  rcases op_nona_order w hq pb pg with bg|⟨t,ht,gt⟩
  · exact .inl (cd_trans w bg gv)
  obtain ⟨i,pt⟩ := op_local_factor w hq pb ht ⟨g,hg,aq_comm w gt (cd_axis w ht)⟩
  obtain ⟨n,ie⟩ := (an_group w).reversible.toProbeSum.total i e
  obtain ⟨y,hy,qt⟩ := cd_mul w hq.1 ht
  obtain ⟨l,_,ru⟩ := cd_mul w hr hu
  have gy := op_reassociate w gt (aq_comm w qt (cd_axis w ht)) (aq_comm w qb (cd_axis w hb))
  have yl := op_unscale w (op_pow_live w hq.2.1 pg) hy gy (op_reassociate w gr ru vu) az
  exact .inr ⟨g,t,i,y,gv,pt,gt,qt,op_power_cancel w hq (rpow_succ pt ie qt) hr hu miss ru yl⟩

#print axioms op_share_pure_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
