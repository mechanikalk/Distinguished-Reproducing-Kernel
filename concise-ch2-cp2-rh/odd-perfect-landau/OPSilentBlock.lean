import OPSilentTake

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

/-- Remove two positions at once from each trail. The even
    position preserves the copies and the odd one gains a factor. -/
theorem op_silent_block (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hk : rc_count Q e o k) (dk : am_mul Q e o d k m)
    (hb : rc_count Q e o b) (db : CountDvd Q e o d b)
    (hq : rc_count Q e o q) (oq : ¬ CountDvd Q e o d q)
    (dq : am_mul Q e o d q z) (bz : IntrinsicSum Q b z c)
    (left : OPTrail Q e o b m u) (right : OPTrail Q e o c m v) (uv : am_mul Q e o u v r)
    (ha : OPSilent Q e o a) (au : CountDvd Q e o a u) (aq : CountDvd Q e o a q)
    (pow : rpow_at Q e o d k h) : OPSilentPortion Q e o a h r := by
  have hd := rc_succ (count_one w) two
  refine rc_induct hk (fun j => ∀ m u v r a h, am_mul Q e o d j m →
    OPTrail Q e o b m u → OPTrail Q e o c m v → am_mul Q e o u v r →
    OPSilent Q e o a → CountDvd Q e o a u → CountDvd Q e o a q →
    rpow_at Q e o d j h → OPSilentPortion Q e o a h r) ?_ ?_ m u v r a h dk left right uv ha au aq pow
  · intro j jo m u v r a h dj left right uv ha au _ pow
    have mo := (am_zero w dj).mpr (.inr jo)
    have ue := op_trail_zero w left mo
    obtain ⟨x,hx,ax⟩ := cd_move w au am_refl ue
    exact op_portion_unit w (factor_one w ha.1 hx ax).1
      (rpow_congr w pow (rpow_zero (cd_axis w hd)) am_refl jo)
      (am_congr w uv am_one_left ue (op_trail_zero w right mo))
  intro i j hi ih ij m u v r a h dj left right uv ha au aq pow
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨m',hm',di⟩ := cd_mul w hd hi
  obtain ⟨k',me⟩ := plus m' e
  have md := ag_distrib w ij di (am_one_right w (cd_axis w hd)) dj
  have km := (rc_add_step w two me).mp md
  obtain ⟨x',bx'⟩ := plus b m'
  obtain ⟨x,xe⟩ := plus x' e
  obtain ⟨y,ye⟩ := plus x e
  have bx := az_rotate w bx' me xe
  have by' := az_rotate w bx km ye
  have ox : ¬ CountDvd Q e o d x := by
    intro dx
    have dx' := cd_add w db (show CountDvd Q e o d m' from ⟨i,hi,di⟩) bx'
    obtain ⟨p,hp,dp⟩ := cd_diff w hd (count_one w) dx' dx xe
    exact am_one_live w (rc_injective w two
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 (factor_one w hd hp dp).1)
  obtain ⟨g,_,_,_,_,_,l₁,r₁,t₁,hg,gm,gq,p₁,sg,yr⟩ :=
    op_silent_take w two three four hb hq oq dq bz (rc_succ hm' me) km left right uv ha au aq by'
      (Or.inl (show SameRow Q e e from am_refl))
  obtain ⟨a',u',v',r',_,_,l₂,r₂,t₂,ha',au',aq',p₂,sg',yr'⟩ :=
    op_silent_take w two three four hb hq oq dq bz hm' me l₁ r₁ t₁ hg gm gq bx
      (Or.inr ⟨(show SameRow Q d d from am_refl),ox⟩)
  obtain ⟨h',_,pi,_⟩ := rpow_total w (cd_axis w hd) hi
  have prev := ih m' u' v' r' a' h' di l₂ r₂ t₂ ha' au' aq' pi
  have mid := op_portion_mul w p₂ prev sg' ((rpow_step w pi ij).mp pow) yr'
  exact op_portion_mul w p₁ mid sg am_one_left yr

#print axioms op_silent_block
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
