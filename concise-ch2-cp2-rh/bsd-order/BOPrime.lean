import BORepeat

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X}

/-- Before a prime the only hit is the unit. -/
theorem bo_before (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (unit : F e e) (hp : CountPrime Q e o p)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (np : Smaller Q e o n p) :
    BOScan Q e o F p n e := by
  refine rc_induct hn (fun x => (¬ SameRow Q x o) → Smaller Q e o x p →
    BOScan Q e o F p x e) ?_ ?_ nn np
  · exact fun _ xo nx => (nx xo).elim
  intro a b ha ih ab _ bp
  have zero := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  have hb := rc_succ ha ab
  rcases hs_row_cases w a o with ao|na
  · have be := am_rev ((rc_add_zero w ao).mp (an_swap w ab))
    have hit : CountDvd Q e o b p :=
      ⟨p,hp.1,am_move w am_one_left (am_rev be) am_refl am_refl⟩
    obtain ⟨v,bv⟩ := data.1 b hb (roc_live w ha ab)
    have ve := data.2.2 b e v e hb (roc_live w ha ab) be bv unit
    exact bo_next ha (bo_start ao am_refl) ab
      (.inl ⟨hit,v,bv,(ag_rows w am_refl ve am_refl).mpr zero⟩)
  have miss : ¬ CountDvd Q e o b p := by
    rintro ⟨k,hk,bk⟩
    have ke := (hp.2.2.2 b k hb hk bk).resolve_left (fun be => na (rc_injective w ab zero be))
    have same := am_congr w (am_one_right w (cd_axis w hb)) bk am_refl (am_rev ke)
    exact read_no_back w bp ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev same)⟩
  exact bo_next ha (ih na (read_smaller_back w ab bp)) ab (.inr ⟨miss,am_refl⟩)

theorem bo_prime_step (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (unit : F e e) (hp : CountPrime Q e o p)
    (old : F p u) (uv : IntrinsicSum Q u e v) : BODiv Q e o F p v := by
  obtain ⟨a,ha,ap⟩ := (rc_cases hp.1).resolve_left hp.2.1
  have na : ¬ SameRow Q a o :=
    fun ao => hp.2.2.1 (am_rev ((rc_add_zero w ao).mp (an_swap w ap)))
  have before := bo_before w data unit hp ha na ⟨e,count_one w,am_one_live w,ap⟩
  exact bo_next ha before ap (.inl ⟨cd_self w hp.1,u,old,an_swap w uv⟩)

/-- At every prime the change of the reading is exactly the
    number of passes. This includes omitted prime coefficients. -/
theorem bo_prime (w : rw_marked Q e o f M D P) (src : BOData Q e o F) (unit : F e e)
    (path : BORepeat Q e o F j G) (hp : CountPrime Q e o p) (old : F p u)
    (read : G p v) : IntrinsicSum Q u j v := by
  have got : (BOData Q e o G ∧ G e e) ∧ ∃ t, G p t ∧ IntrinsicSum Q u j t := by
    refine path (fun a H => (BOData Q e o H ∧ H e e) ∧ ∃ x, H p x ∧ IntrinsicSum Q u a x)
      (fun _ ao => ⟨⟨src,unit⟩,u,old,(rc_add_zero w ao).mpr am_refl⟩) ?_
    rintro a b H ⟨⟨data,one⟩,x,hx,ux⟩ ab
    obtain ⟨y,xy⟩ := (an_group w).reversible.toProbeSum.total x e
    have first := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
    have one' : BODiv Q e o H e e := bo_next (rc_null am_refl) (bo_start am_refl am_refl) first
      (.inl ⟨cd_self w (count_one w),e,one,first⟩)
    exact ⟨⟨bo_repeat_data w data,one'⟩,y,bo_prime_step w data one hp hx xy,az_rotate w ux ab xy⟩
  obtain ⟨⟨data,_⟩,t,ht,ut⟩ := got
  exact (ag_rows w am_refl am_refl (data.2.2 p p t v hp.1 hp.2.1 am_refl ht read)).mp ut

#print axioms bo_before
#print axioms bo_prime_step
#print axioms bo_prime
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
