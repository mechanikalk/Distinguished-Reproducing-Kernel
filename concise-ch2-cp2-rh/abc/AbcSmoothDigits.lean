import AbcSmooth

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s j m d W p a x : X}

/-- Remove the full p-power, allowing exponent zero. The remaining
    primes divide a and the original multiplicity cap still applies. -/
theorem abc_smooth_strip (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (ha : rc_count Q e o a) (pa : am_mul Q e o p a s)
    (md : IntrinsicSum Q m e d) (hit : AbcSmooth Q e o s x) (cap : AbcCap Q e o x m) :
    ∃ v b z, rc_count Q e o v ∧ Smaller Q e o v d ∧ rpow_at Q e o p v b ∧
      am_mul Q e o b z x ∧ AbcSmooth Q e o a z ∧ AbcCap Q e o z m := by
  obtain ⟨hx,nx,support⟩ := hit
  obtain ⟨v,tv⟩ := tally_exists w (hit_weight w p) hx nx
  have hv := tally_output w (hit_weight w p) tv
  obtain ⟨⟨b,pv,z,hz,bz⟩,top⟩ := multiplicity_greatest w hp tv
  have hb := abc_power_count w hp.1 pv
  have nz : ¬ SameRow Q z o := fun zo => nx ((am_zero w bz).mpr (.inr zo))
  have zx : CountDvd Q e o z x := ⟨b,hb,aq_comm w bz (cd_axis w hz)⟩
  have fresh : ¬ CountDvd Q e o p z := by
    rintro ⟨u,hu,pu⟩
    obtain ⟨k,ve⟩ := (an_group w).reversible.toProbeSum.total v e
    obtain ⟨t,_,pb⟩ := cd_mul w hp.1 hb
    have tu := am_compose w (aq_comm w pb (cd_axis w hb)) pu bz
    exact read_no_back w (show Smaller Q e o v k from ⟨e,count_one w,am_one_live w,ve⟩)
      (top k t (rpow_succ pv ve pb) ⟨u,hu,tu⟩)
  refine ⟨v,b,z,hv,pairing_below w md (cap p v hp tv),pv,bz,⟨hz,nz,?_⟩,?_⟩
  · intro q hq qz
    have qs := support q hq (cd_trans w qz zx)
    exact (count_euclid w hq hp.1 ha pa qs).resolve_left fun qp =>
      fresh (cd_move w qz (am_rev (abc_prime_equal w hp hq qp)) am_refl)
  intro q i hq ti
  obtain ⟨k,tk⟩ := tally_exists w (hit_weight w q) hx nx
  exact within_trans w (multiplicity_forward w zx q i k hq ti tk) (cap q k hq tk)

/-- Along the prime decomposition of the squarefree support, append
    the removed exponent as a digit in base m+1. Agreement of codes
    recovers the exponent and the preceding code, hence the input row. -/
theorem abc_smooth_digits (w : rw_marked Q e o f M D P)
    (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o) (one : AbcCap Q e o s e)
    (len : CountLength Q e o s j) (hm : rc_count Q e o m) (md : IntrinsicSum Q m e d)
    (dj : rpow_at Q e o d j W) :
    AbcSmoothCodes Q e o W (fun x => AbcSmooth Q e o s x ∧ AbcCap Q e o x m) := by
  have hd := rc_succ hm md
  let S := fun a => AbcCap Q e o a e → ∀ i b, CountLength Q e o a i →
    rpow_at Q e o d i b →
      AbcSmoothCodes Q e o b (fun x => AbcSmooth Q e o a x ∧ AbcCap Q e o x m)
  refine count_prime_induction w hs ns S ?_ ?_ one j W len dj
  · intro a ae _ i b len' db
    have be := (rpow_zero_iff w (cd_axis w hd) (tally_unit w len' ae)).mp db
    have nb : ¬ SameRow Q b o := fun bo => am_one_live w (am_trans (am_rev be) bo)
    refine ⟨fun x _ => SameRow Q x e,?_,fun _ _ _ _ xe ye _ => am_trans xe (am_rev ye)⟩
    rintro x ⟨⟨hx,nx,support⟩,_⟩
    refine ⟨o,rc_null am_refl,⟨b,abc_power_count w hd db,nb,
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) b).1⟩,?_⟩
    refine (hs_row_cases w x e).resolve_right ?_
    intro ne
    obtain ⟨p,hp,px⟩ := count_prime_factor w hx nx ne
    obtain ⟨q,hq,pq⟩ := support p hp px
    exact hp.2.2.1 (factor_one w hp.1 hq (am_move w pq am_refl am_refl ae)).1
  intro p a s' hp ha na ih pa cap j' W' len' dj'
  obtain ⟨i,g,prev,ge,ig⟩ := tally_strip w (length_weight w) len' hp ha pa
  have ij := (ag_rows w am_refl ge am_refl).mp ig
  obtain ⟨b,_,di,_⟩ := rpow_total w (cd_axis w hd) (tally_output w (length_weight w) prev)
  have db := (rpow_step w di ij).mp dj'
  obtain ⟨R,encode,decode⟩ := ih (abc_single_strip w hp ha na pa cap).1 i b prev di
  refine ⟨fun x k => ∃ u v t h z, rc_count Q e o u ∧ rc_count Q e o v ∧
    Smaller Q e o v d ∧ am_mul Q e o d u t ∧ IntrinsicSum Q t v k ∧ R z u ∧
    rpow_at Q e o p v h ∧ am_mul Q e o h z x,?_,?_⟩
  · rintro x ⟨hit,limit⟩
    obtain ⟨v,h,z,hv,vd,pv,hz,old⟩ := abc_smooth_strip w hp ha pa md hit limit
    obtain ⟨u,hu,ub,zu⟩ := encode z old
    obtain ⟨t,ht,du⟩ := cd_mul w hd hu
    obtain ⟨k,tv⟩ := (an_group w).reversible.toProbeSum.total t v
    exact ⟨k,count_add w ht hv tv,abc_smooth_pack w hu ub hv vd hd db du tv,
      u,v,t,h,z,hu,hv,vd,du,tv,zu,pv,hz⟩
  rintro x y k l ⟨u,v,t,h,z,hu,hv,vd,du,tv,zu,pv,hz⟩
    ⟨u',v',t',h',z',hu',hv',vd',du',tv',zu',pv',hz'⟩ kl
  obtain ⟨uu,vv⟩ := abc_smooth_unpack w hu hv vd hu' hv' vd' du tv du' tv' kl
  exact am_congr w hz hz' (rpow_congr w pv pv' am_refl vv) (decode z z' u u' zu zu' uu)

#print axioms abc_smooth_strip
#print axioms abc_smooth_digits
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
