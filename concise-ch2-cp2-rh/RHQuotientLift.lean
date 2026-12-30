import RHCrossVolume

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

variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool}
variable {A B C E F G H I J N S T U V W Y Z : X × X × X}

variable {ν : (X × X × X) → (X × X × X) → (X × X × X) → X → Prop}
variable {A' B' C' E' F' G' : X × X × X} {a' b' c' d' i' j' k' l' : X}

/-- A different lift of one pencil member changes the entire bracket
    column by one nonzero scalar. Only equality of the joins is used. -/
def LiftScale (Q : X → X → Prop) (e o : X) (E A U : X × X × X) (l : X) : Prop :=
  Aligned Q e l ∧ ¬ SameRow Q l o ∧
    ∀ {B i j}, hp_det Q e o E A B i → am_mul Q e o l i j → hp_det Q e o E U B j

theorem lift_scale (w : rw_marked Q e o f M D P)
    (he : hp_axes Q e E) (ha : hp_axes Q e A) (hu : hp_axes Q e U)
    (same : SameJoin Q e o E A E U) : ∃ l, LiftScale Q e o E A U l := by
  obtain ⟨_,ep⟩ := hp_coords_total w he
  obtain ⟨_,ax⟩ := hp_coords_total w ha
  obtain ⟨_,ux⟩ := hp_coords_total w hu
  obtain ⟨_,_,left⟩ := hp_polar_total w true ep ax
  obtain ⟨_,_,right⟩ := hp_polar_total w true ep ux
  obtain ⟨k,nk,kt,kp⟩ := (join_ray_iff w left right).mp same
  obtain ⟨l,rl,kl,_⟩ := am_star_total w (ad_axis w kt)
  refine ⟨l,rl,fun z => nk ((aq_star_zero w kl).mp z),?_⟩
  intro B i j det ij
  obtain ⟨_,bz⟩ := hp_coords_total w det.2.2.1
  exact (pole_eval_iff w right bz).mpr (hs_second w ((pole_eval_iff w left bz).mp det) kl kt kp ij)

theorem lift_last (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (sc : LiftScale Q e o E A U l)
    (vol : hp_det Q e o E B A i) (ij : am_mul Q e o l i j) : hp_det Q e o E B U j := by
  have law := det_volume w
  obtain ⟨k,rev⟩ := hp_det_total w vol.1 vol.2.2.1 vol.2.1
  have neg := volume_exchange w law vol.2.2.1 vol.1 vol.2.1
    (hp_rotate_det w (hp_rotate_det w vol)) (hp_rotate_det w (hp_rotate_det w rev))
  obtain ⟨s,lk,_⟩ := am_total w sc.1 k
  have got := sc.2.2 rev lk
  obtain ⟨t,out⟩ := hp_det_total w vol.1 vol.2.1 got.2.1
  have flip := volume_exchange w law got.2.2.1 vol.1 got.2.1
    (hp_rotate_det w (hp_rotate_det w got)) (hp_rotate_det w (hp_rotate_det w out))
  have eq : j = t := pin (rw_exact pin (hp_det_axis w out))
    (an_unique w (an_swap w (ag_distrib w neg ij lk (am_zero_right w sc.1))) flip)
  subst j
  exact out

theorem lift_both (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (left : LiftScale Q e o E A U a) (right : LiftScale Q e o E B V b)
    (ab : am_mul Q e o a b l) (vol : hp_det Q e o E A B i) (ij : am_mul Q e o l i j) :
    hp_det Q e o E U V j := by
  obtain ⟨k,bi,_⟩ := am_total w right.1 i
  obtain ⟨_,ak,_⟩ := am_total w left.1 k
  exact left.2.2 (lift_last w pin right vol bi)
    (am_move w ak am_refl am_refl (am_rev (am_assoc w ab bi ij ak)))

/-- Four independent changes of lift, including translations along E.
    The equivalence also preserves failure of the denominator test. -/
theorem cross_lifts (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (he : hp_axes Q e E) (ha : hp_axes Q e A) (hb : hp_axes Q e B)
    (hc : hp_axes Q e C) (hf : hp_axes Q e F)
    (hu : hp_axes Q e U) (hv : hp_axes Q e V) (hy : hp_axes Q e Y) (hz : hp_axes Q e Z)
    (au : SameJoin Q e o E A E U) (bv : SameJoin Q e o E B E V)
    (cy : SameJoin Q e o E C E Y) (fz : SameJoin Q e o E F E Z) :
    LineCross Q e o (hp_det Q e o) E A B C F r ↔ LineCross Q e o (hp_det Q e o) E U V Y Z r := by
  obtain ⟨a,sa⟩ := lift_scale w he ha hu au
  obtain ⟨b,sb⟩ := lift_scale w he hb hv bv
  obtain ⟨c,sc⟩ := lift_scale w he hc hy cy
  obtain ⟨d,sd⟩ := lift_scale w he hf hz fz
  obtain ⟨t,ab,_⟩ := am_total w sa.1 b
  obtain ⟨_,cd,_⟩ := am_total w sc.1 d
  obtain ⟨_,tot,_⟩ := am_total w (am_closed w cd sd.1) t
  obtain ⟨_,ca,_⟩ := am_total w sc.1 a
  obtain ⟨_,db,_⟩ := am_total w sd.1 b
  obtain ⟨_,cb,_⟩ := am_total w sc.1 b
  obtain ⟨_,da,_⟩ := am_total w sd.1 a
  have live := aq_live w tot (aq_live w cd sc.2.1 sd.2.1) (aq_live w ab sa.2.1 sb.2.1)
  exact cross_transport w (det_volume w) he ha hb hc hf (aq_quad w cd ab ca db tot)
    (aq_quad w cd (aq_comm w ab sb.1) cb da tot) live (am_closed w db sb.1) (am_closed w da sa.1)
    (lift_both w pin sc sa ca) (lift_both w pin sd sb db) (lift_both w pin sc sb cb)
    (lift_both w pin sd sa da)

/-- Replacing A by a nonzero multiple plus any multiple of E preserves
    its pencil member, even before we impose any denominator test. -/
theorem lift_add (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (he : hp_axes Q e E) (ha : hp_axes Q e A) (nl : ¬ SameRow Q l o)
    (la : hp_smul Q e o l A B) (ke : hp_smul Q e o k E C) (bc : hp_add Q B C U) :
    SameJoin Q e o E A E U := by
  have law := det_volume w
  have z := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have change {Y : X × X × X} {i j : X} (h : hp_det Q e o E A Y i) (ij : am_mul Q e o l i j) :
      hp_det Q e o E U Y j := by
    have rot := hp_rotate_det w (hp_rotate_det w h)
    have rep := hp_rotate_det w (law.2.2.2.1 he h.2.2.1)
    exact hp_rotate_det w (law.2.2.2.2.2 (law.2.2.2.2.1 rot la ij)
      (law.2.2.2.2.1 rep ke (am_zero_right w (ad_axis w ke.1))) bc (z j).2)
  intro Y
  refine ⟨fun h => change h (am_zero_right w (ad_axis w la.1)),?_⟩
  intro h
  obtain ⟨i,vol⟩ := hp_det_total w he ha h.2.2.1
  obtain ⟨_,li,_⟩ := am_total w (ad_axis w la.1) i
  have eq : i = o := pin (rw_exact pin (am_null w))
    (((am_zero w li).mp (hp_det_unique w (change vol li) h)).resolve_left nl)
  subst i
  exact vol

#print axioms LiftScale
#print axioms lift_scale
#print axioms lift_last
#print axioms lift_both
#print axioms cross_lifts
#print axioms lift_add
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
