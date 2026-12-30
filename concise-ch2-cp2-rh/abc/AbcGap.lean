import AbcPack
import AbcSplitRadical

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

/-- Every count occurs as a gap in the existing two-multiple test.
    Scale the unit witness, retaining both possible orders. -/
theorem abc_gap_exists (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b) (cop : CountCoprime Q e o a b)
    (hd : rc_count Q e o d) : CountBezout Q e o a b d := by
  obtain ⟨x,y,i,j,hx,hy,ax,by',gap⟩ := (count_coprime_bezout w ha hb).mp cop
  obtain ⟨p,hp,dx⟩ := cd_mul w hd hx
  obtain ⟨q,hq,dy⟩ := cd_mul w hd hy
  obtain ⟨m,_,di⟩ := cd_mul w hd (count_mul w ha hx ax)
  obtain ⟨n,_,dj⟩ := cd_mul w hd (count_mul w hb hy by')
  obtain ⟨_,_,da⟩ := cd_mul w hd ha
  obtain ⟨_,_,db⟩ := cd_mul w hd hb
  refine ⟨p,q,m,n,hp,hq,az_exchange w da (aq_comm w da (cd_axis w ha)) ax dx di,
    az_exchange w db (aq_comm w db (cd_axis w hb)) by' dy dj,?_⟩
  have de := am_one_right w (cd_axis w hd)
  exact gap.elim (fun h => .inl (ag_distrib w h di de dj))
    (fun h => .inr (ag_distrib w h dj de di))

/-- With x already in the a-image, a gap from x to bp belongs
    to that image exactly when p does. This works in both orders. -/
theorem abc_gap_leg (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b) (nb : ¬ SameRow Q b o)
    (cop : CountCoprime Q e o a b) (hp : rc_count Q e o p) (hd : rc_count Q e o d)
    (ax : CountDvd Q e o a x) (bp : am_mul Q e o b p y)
    (gap : IntrinsicSum Q x d y ∨ IntrinsicSum Q y d x) :
    CountDvd Q e o a d ↔ CountDvd Q e o a p := by
  constructor
  · intro ad
    have ay := gap.elim (fun h => cd_add w ax ad h)
      (fun h => cd_diff w ha (count_mul w hb hp bp) ad ax (an_swap w h))
    obtain ⟨_,_,ba⟩ := cd_mul w hb ha
    exact abc_dvd_cancel w nb ba bp (crt_product_dvd w hb ha ba
      (fun k hk kb ka => cop k hk ka kb) ⟨p,hp,bp⟩ ay) ha
  intro ap
  have ay := cd_trans w ap ⟨b,hb,aq_comm w bp (cd_axis w hp)⟩
  exact gap.elim (fun h => cd_diff w ha hd ax ay h) (fun h => cd_diff w ha hd ay ax h)

/-- Compare the two products aq and bp. Adding ap to each
    gives at and cp, so the output sum tests the very same gap. -/
theorem abc_gap_three (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b) (na : ¬ SameRow Q a o)
    (nb : ¬ SameRow Q b o) (cop : CountCoprime Q e o a b) (sum : IntrinsicSum Q a b c)
    (hp : rc_count Q e o p) (hq : rc_count Q e o q) (pq : IntrinsicSum Q p q t)
    (aq : am_mul Q e o a q x) (bp : am_mul Q e o b p y) (hd : rc_count Q e o d)
    (gap : IntrinsicSum Q x d y ∨ IntrinsicSum Q y d x) :
    (CountDvd Q e o a d ↔ CountDvd Q e o a p) ∧
    (CountDvd Q e o b d ↔ CountDvd Q e o b q) ∧
    (CountDvd Q e o c d ↔ CountDvd Q e o c t) := by
  have hc := count_add w ha hb sum
  have ht := count_add w hp hq pq
  have ac := (abc_support_coprime w ha hb sum cop).1
  obtain ⟨i,_,ap⟩ := cd_mul w ha hp
  obtain ⟨j,_,at'⟩ := cd_mul w ha ht
  obtain ⟨k,_,cp⟩ := cd_mul w hc hp
  have ix := ag_distrib w pq ap aq at'
  have iy := ad_right w (an_group w) sum ap bp cp
  exact ⟨abc_gap_leg w ha hb nb cop hp hd ⟨q,hq,aq⟩ bp gap,
    abc_gap_leg w hb ha na (fun l hl lb la => cop l hl la lb) hq hd ⟨p,hp,bp⟩ aq
      (gap.elim Or.inr Or.inl),
    abc_gap_leg w hc ha na (fun l hl lc la => ac l hl la lc) ht hd ⟨p,hp,cp⟩ at'
      (gap.elim (fun h => .inr (bezout_translate w h ix iy))
        (fun h => .inl (bezout_translate w h iy ix)))⟩

#print axioms abc_gap_exists
#print axioms abc_gap_leg
#print axioms abc_gap_three
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
