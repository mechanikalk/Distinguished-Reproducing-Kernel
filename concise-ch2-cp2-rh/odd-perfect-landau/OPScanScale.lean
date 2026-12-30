import OPPowRise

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

/-- Successive doublings give 32. A common multiple through
    b+32+1 then exceeds b, two and 32. -/
theorem op_scan_scale (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hb : rc_count Q e o b) :
    ∃ i j k r g, IntrinsicSum Q d d i ∧ IntrinsicSum Q i i j ∧
      IntrinsicSum Q j j k ∧ IntrinsicSum Q k k r ∧
      rc_count Q e o g ∧ (¬ SameRow Q g o) ∧ Smaller Q e o b g ∧
      Smaller Q e o d g ∧ Smaller Q e o r g ∧
      ∀ x, rc_count Q e o x → (¬ SameRow Q x o) → Within Q e o x b → CountDvd Q e o x g := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨i,dd⟩ := plus d d
  obtain ⟨j,ii⟩ := plus i i
  obtain ⟨k,jj⟩ := plus j j
  obtain ⟨r,kk⟩ := plus k k
  obtain ⟨y,br⟩ := plus b r
  obtain ⟨s,ye⟩ := plus y e
  have hd := rc_succ (count_one w) two
  have hi := count_add w hd hd dd
  have hj := count_add w hi hi ii
  have hk := count_add w hj hj jj
  have hr := count_add w hk hk kk
  have hy := count_add w hb hr br
  have hs := rc_succ hy ye
  obtain ⟨g,hg,ng,all⟩ := count_common_multiple w hs
  have sg := divisor_within w hs ng (all s hs (roc_live w hy ye)
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩)
  have ys : Smaller Q e o y s := ⟨e,count_one w,am_one_live w,ye⟩
  have ry : Within Q e o r y := ⟨b,hb,an_swap w br⟩
  have by' : Within Q e o b y := ⟨r,hr,br⟩
  have dy : Within Q e o d y := within_trans w ⟨d,hd,dd⟩ (within_trans w ⟨i,hi,ii⟩
    (within_trans w ⟨j,hj,jj⟩ (within_trans w ⟨k,hk,kk⟩ ry)))
  have above : ∀ x, rc_count Q e o x → Within Q e o x y → Smaller Q e o x g :=
    fun _ hx xy => (op_bound w hg hx).resolve_left (fun gx =>
      read_no_back w ys (within_trans w sg (within_trans w gx xy)))
  exact ⟨i,j,k,r,g,dd,ii,jj,kk,hg,ng,above b hb by',above d hd dy,
    above r hr ry,
    fun x hx nx xb => all x hx nx (within_trans w xb (within_trans w by' ⟨e,count_one w,ye⟩))⟩

/-- An input strictly below l has norm at most l². -/
theorem op_scan_norm (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (hl : rc_count Q e o l) (nl : ¬ SameRow Q l o)
    (xl : Smaller Q e o x l) (xx : am_mul Q e o x x c)
    (ce : IntrinsicSum Q c e j) (ll : am_mul Q e o l l u) : Within Q e o j u := by
  obtain ⟨p,_,lx⟩ := cd_mul w hl hx
  have pu := op_growth_three_scale w hl nl xl lx ll
  obtain ⟨r,hr,_,xr⟩ := xl
  have cp := op_within_mul w hx ⟨r,hr,xr⟩ xx (aq_comm w lx (cd_axis w hx))
  have cu := (op_bound w (count_mul w hl hl ll) (count_mul w hx hx xx)).resolve_left
    (fun uc => read_no_back w pu (within_trans w uc cp))
  obtain ⟨q,hq,nq,cq⟩ := cu
  obtain ⟨t,ht,te⟩ := (rc_cases hq).resolve_left nq
  exact ⟨t,ht,an_swap w (az_rotate w te (an_swap w ce) (an_swap w cq))⟩

#print axioms op_scan_scale
#print axioms op_scan_norm
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
