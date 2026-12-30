import BUReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop} {F : X → X → Prop}
variable {e o f a b d k p r t u v x : X}

/-- Every proper divisor of the next power divides the current one.
    A prime in the nonunit cofactor must agree with p. -/
theorem bv_proper (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (pk : rpow_at Q e o p k d) (pd : am_mul Q e o p d b)
    (hx : rc_count Q e o x) (xb : Smaller Q e o x b) :
    CountDvd Q e o x b ↔ CountDvd Q e o x d := by
  obtain ⟨hd,nd⟩ := tally_input w ((multiplicity_power w hp pk p).1 am_refl)
  refine ⟨?_,fun div => cd_trans w div ⟨p,hp.1,aq_comm w pd (cd_axis w hd)⟩⟩
  rintro ⟨y,hy,xy⟩
  have ny := fun yo => aq_live w pd hp.2.1 nd ((am_zero w xy).mpr (.inr yo))
  have ne : ¬ SameRow Q y e := by
    intro ye
    have bx := am_congr w xy (am_one_right w (cd_axis w hx)) am_refl ye
    exact read_no_back w xb ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr bx⟩
  obtain ⟨q,hq,c,hc,qc⟩ := count_prime_factor w hy ny ne
  obtain ⟨z,hz,cx⟩ := cd_mul w hc hx
  have qz := bhc_assoc w qc cx (aq_comm w xy (cd_axis w hy))
  obtain ⟨j,kj⟩ := (an_group w).reversible.toProbeSum.total k e
  have pj := rpow_succ pk kj pd
  have pq := (hs_row_cases w p q).resolve_right (fun diff =>
    (multiplicity_support w hq ((multiplicity_power w hp pj q).2 diff)).mp ⟨z,hz,qz⟩ am_refl)
  have pz := am_move w qz (am_rev pq) am_refl am_refl
  have zd := (am_cancel w hp.2.1 pz pd).mpr am_refl
  exact ⟨c,hc,am_move w (aq_comm w cx (cd_axis w hx)) am_refl am_refl zd⟩

/-- A scan before b uses the same hits as the scan for d. Once it
    reaches d, each remaining step before b leaves the sum unchanged. -/
theorem bv_prefix (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (proper : ∀ x, rc_count Q e o x → Smaller Q e o x b →
      (CountDvd Q e o x b ↔ CountDvd Q e o x d))
    (first : BODiv Q e o F d u) (scan : BOScan Q e o F b a r)
    (ab : Smaller Q e o a b) (da : Within Q e o d a) : SameRow Q u r := by
  refine (scan (fun x v => Smaller Q e o x b → BOScan Q e o F d x v ∧
    (Within Q e o d x → SameRow Q u v)) ?_ ?_ ab).2 da
  · intro x v xo vo _
    refine ⟨bo_start xo vo,?_⟩
    rintro ⟨c,hc,dc⟩
    exact (nd (ro_proper w (roc_nonnegative w hd) (roc_nonnegative w hc)
      ((ag_rows w am_refl am_refl xo).mp dc)).1).elim
  intro i x j v hi ih ix step xb
  have hx := rc_succ hi ix
  have prev := ih (read_smaller_back w ix xb)
  have now : BOScan Q e o F d x v := by
    refine bo_next hi prev.1 ix ?_
    rcases step with ⟨hit,add⟩|⟨miss,jv⟩
    · exact .inl ⟨(proper x hx xb).mp hit,add⟩
    exact .inr ⟨fun hit => miss ((proper x hx xb).mpr hit),jv⟩
  refine ⟨now,?_⟩
  intro dx
  rcases hs_row_cases w d x with eq|ne
  · exact bo_prefix w am_refl (fun a b s t ha na _ => data.2.2 a b s t ha na)
      first now eq
  rcases step with ⟨hit,_⟩|⟨_,jv⟩
  · have xd := divisor_within w hx nd ((proper x hx xb).mp hit)
    exact (ne (count_bound_antisymm w dx xd)).elim
  exact am_trans (prev.2 (bqh_back w ix dx ne)) jv

/-- On successive prime powers the new divisor sum gains exactly
    the old reading at the larger power, including at omitted primes. -/
theorem bv_power (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hp : CountPrime Q e o p) (pk : rpow_at Q e o p k d) (pd : am_mul Q e o p d b)
    (first : BODiv Q e o F d u) (old : F b v) (next : BODiv Q e o F b t) :
    IntrinsicSum Q u v t := by
  obtain ⟨hd,nd⟩ := tally_input w ((multiplicity_power w hp pk p).1 am_refl)
  have hb := count_mul w hp.1 hd pd
  have nb := aq_live w pd hp.2.1 nd
  rcases bo_cases next with ⟨bo,_⟩|⟨a,r,ha,scan,ab,step⟩
  · exact (nb bo).elim
  have dp := aq_comm w pd (cd_axis w hd)
  have db := cd_drop w hd hp.1 nb dp hp.2.2.1
  have da := bqh_back w ab (divisor_within w hd nb ⟨p,hp.1,dp⟩)
    (fun eq => read_no_back w db ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev eq)⟩)
  have ur := bv_prefix w data hd nd (fun _ => bv_proper w hp pk pd) first scan
    ⟨e,count_one w,am_one_live w,ab⟩ da
  obtain ⟨_,s,entry,rs⟩ := step.resolve_right (fun miss => miss.1 (cd_self w hb))
  have vs := data.2.2 b b v s hb nb am_refl old entry
  exact (ag_rows w ur vs am_refl).mpr rs

#print axioms bv_proper
#print axioms bv_prefix
#print axioms bv_power
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
