import OPComposeLegs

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

/-- The difference ac−bd contains (a−b)c and the sum ad+bc
    contains bc. Both coordinates therefore reach c. -/
theorem op_cross_bounds (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b)
    (hc : rc_count Q e o c) (hd : rc_count Q e o d)
    (ba : Smaller Q e o b a) (nb : ¬ SameRow Q b o)
    (dc : Smaller Q e o d c) (ec : Smaller Q e o e c)
    (ac : am_mul Q e o a c j) (bd : am_mul Q e o b d k)
    (ad : am_mul Q e o a d l) (bc : am_mul Q e o b c m) :
    ∃ u v, rc_count Q e o u ∧ rc_count Q e o v ∧ IntrinsicSum Q k u j ∧
      IntrinsicSum Q l m v ∧ Smaller Q e o e u ∧ Smaller Q e o e v := by
  have law := an_group w
  have plus := law.reversible.toProbeSum.total
  obtain ⟨x,hx,nx,bx⟩ := ba
  obtain ⟨y,hy,_,dy⟩ := dc
  obtain ⟨s,hs,ks⟩ := op_within_mul w hb (show Within Q e o d c from ⟨y,hy,dy⟩) bd bc
  obtain ⟨t,ht,cx⟩ := cd_mul w hc hx
  have mt := ad_right w law bx bc (aq_comm w cx (cd_axis w hx)) ac
  obtain ⟨u,st⟩ := plus s t
  obtain ⟨v,lm⟩ := plus l m
  have hl := count_mul w ha hd ad
  have hu := count_add w hs ht st
  have hv := count_add w hl (count_mul w hb hc bc) lm
  obtain ⟨p,hp,pe⟩ := (rc_cases hx).resolve_left nx
  obtain ⟨q,hq,qe⟩ := (rc_cases hb).resolve_left nb
  have ce := am_one_right w (cd_axis w hc)
  have ct := op_within_mul w hc ⟨p,hp,an_swap w pe⟩ ce cx
  have cm := op_within_mul w hc ⟨q,hq,an_swap w qe⟩ ce (aq_comm w bc (cd_axis w hc))
  have cu := within_trans w ct (show Within Q e o t u from ⟨s,hs,an_swap w st⟩)
  have cv := within_trans w cm (show Within Q e o m v from ⟨l,hl,an_swap w lm⟩)
  exact ⟨u,v,hu,hv,az_rotate w ks st mt,lm,
    (op_bound w hu (count_one w)).resolve_left (fun ue => read_no_back w ec (within_trans w cu ue)),
    (op_bound w hv (count_one w)).resolve_left (fun ve => read_no_back w ec (within_trans w cv ve))⟩

#print axioms op_cross_bounds
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
