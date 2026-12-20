import OPTripleMirror

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- If q ≤ v, then x(x+1)+q ≤ q(x+1) ≤ qv. Comparing this with
    qv = x(x+1)+1 would force q to be at most one. -/
theorem op_triple_drop (w : rw_marked Q e o f M D P)
    (hq : rc_count Q e o q) (nq : ¬ SameRow Q q o) (ne : ¬ SameRow Q q e)
    (hx : rc_count Q e o x) (xe : IntrinsicSum Q x e z) (zq : Within Q e o z q)
    (prod : am_mul Q e o x z a) (ue : IntrinsicSum Q a e u)
    (hv : rc_count Q e o v) (qv : am_mul Q e o q v u) : Smaller Q e o v q := by
  apply (op_bound w hq hv).resolve_left
  intro le
  obtain ⟨g,_,qx⟩ := cd_mul w hq hx
  obtain ⟨h,_,qz⟩ := cd_mul w hq (rc_succ hx xe)
  have ag := op_within_mul w hx zq prod (aq_comm w qx (cd_axis w hx))
  have hu := op_within_mul w hq (within_trans w zq le) qz qv
  have gq := ag_distrib w xe qx (am_one_right w (cd_axis w hq)) qz
  obtain ⟨s,aq⟩ := (an_group w).reversible.toProbeSum.total a q
  have sh := (op_shift w (an_swap w aq) (an_swap w gq)).mpr ag
  obtain ⟨r,hr,qr⟩ := (op_shift w aq ue).mp (within_trans w sh hu)
  exact ne ((count_partition w hq hr qr).resolve_left (fun pair => nq pair.1)).1

/-- The exclusion holds for every divisor. A divisor q with q+1
    divisible by three would give a smaller such divisor v, since
    (q+1)v is the selected consecutive product plus v+1. -/
theorem op_triple_descent (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (hq : rc_count Q e o q) (qe : IntrinsicSum Q q e i)
    (hx : rc_count Q e o x) (xe : IntrinsicSum Q x e z)
    (prod : am_mul Q e o x z a) (ue : IntrinsicSum Q a e u) (qu : CountDvd Q e o q u) :
    ¬ CountDvd Q e o t i := by
  have ht := count_prime_three w two three
  have td := fixed_small_nonmultiple w ht.1 ht.2.1 (rc_succ (count_one w) two)
    (roc_live w (count_one w) two) ⟨e,count_one w,am_one_live w,three⟩
  refine row_count_descent w (fun q => ∀ i x z a u, IntrinsicSum Q q e i → rc_count Q e o x →
    IntrinsicSum Q x e z → am_mul Q e o x z a → IntrinsicSum Q a e u →
    CountDvd Q e o q u → ¬ CountDvd Q e o t i) ?_ hq i x z a u qe hx xe prod ue qu
  intro q hq ih i x z a u qe hx xe prod ue qu ti
  have nq : ¬ SameRow Q q o := by
    obtain ⟨k,_,qk⟩ := qu
    exact fun qo => roc_live w (count_mul w hx (rc_succ hx xe) prod) ue ((am_zero w qk).mpr (.inl qo))
  have ne : ¬ SameRow Q q e := fun same =>
    td (cd_move w ti am_refl ((an_group w).single ((ag_rows w same am_refl am_refl).mp qe) two))
  obtain ⟨y,l,r,s,hy,yl,lq,yr,re,⟨v,hv,qv⟩,tr⟩ :=
    op_triple_reduce w two three hq nq qe ti hx xe prod ue qu
  have drop := op_triple_drop w hq nq ne hy yl lq yr re hv qv
  obtain ⟨b,_,iv⟩ := cd_mul w (rc_succ hq qe) hv
  obtain ⟨j,ve⟩ := (an_group w).reversible.toProbeSum.total v e
  have sv := ad_right w (an_group w) qe qv am_one_left iv
  have tj := cd_diff w ht.1 (rc_succ hv ve) tr (cd_trans w ti ⟨v,hv,iv⟩)
    (az_rotate w re (an_swap w ve) sv)
  exact ih v hv drop j y l r s ve hy yl yr re ⟨q,hq,aq_comm w qv (cd_axis w hv)⟩ tj

/-- Every prime divisor of the successor of a consecutive product
    is three or has remainder one modulo three. -/
theorem op_triple_class (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (hq : CountPrime Q e o q)
    (hx : rc_count Q e o x) (xe : IntrinsicSum Q x e z)
    (prod : am_mul Q e o x z a) (ue : IntrinsicSum Q a e u) (qu : CountDvd Q e o q u) :
    SameRow Q q t ∨ CongruentCount Q e o t q e := by
  have ht := count_prime_three w two three
  obtain ⟨i,qe⟩ := (an_group w).reversible.toProbeSum.total q e
  rcases op_triple_cases w two three hq.1 qe with ⟨k,hk,tk⟩|unit|ti
  · have ke := (hq.2.2.2 t k ht.1 hk tk).resolve_left ht.2.2.1
    exact .inl (am_congr w tk (am_one_right w (cd_axis w ht.1)) am_refl ke)
  · exact .inr unit
  exact (op_triple_descent w two three hq.1 qe hx xe prod ue qu ti).elim

#print axioms op_triple_drop
#print axioms op_triple_descent
#print axioms op_triple_class
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
