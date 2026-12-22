import OPTriDonor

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

/-- In (tb)s = (tg)a the reading tb takes a single t.
    The other factor b misses t, so the entire power g
    passes to s and the quotient divides a. -/
theorem op_tri_quotient (w : rw_marked Q e o f M D P)
    (ht : CountPrime Q e o t) (tl : rpow_at Q e o t l g) (tg : am_mul Q e o t g n)
    (hr : CountPrime Q e o r) (rk : rpow_at Q e o r k a) (na : am_mul Q e o n a u)
    (hb : rc_count Q e o b) (miss : ¬ CountDvd Q e o t b) (tb : am_mul Q e o t b z)
    (hs : rc_count Q e o s) (zs : am_mul Q e o z s u) :
    ∃ i v, rpow_at Q e o r i v ∧ am_mul Q e o b v a ∧
      CountDvd Q e o v a ∧ am_mul Q e o g v s := by
  obtain ⟨hg,ng⟩ := tally_input w ((multiplicity_power w ht tl t).1 am_refl)
  have ha := op_period_power_count w hr.1 rk
  obtain ⟨x,_,ga⟩ := cd_mul w hg ha
  obtain ⟨y,_,bs⟩ := cd_mul w hb hs
  have yx := (am_cancel w ht.2.1 (op_reassociate w tb bs zs)
    (op_reassociate w tg ga na)).mpr am_refl
  have bx := am_move w bs am_refl am_refl yx
  obtain ⟨v,hv,gv⟩ := op_power_cancel w ht tl hb hs miss bx ⟨a,ha,ga⟩
  obtain ⟨c,_,bg⟩ := cd_mul w hb hg
  obtain ⟨f',_,bv⟩ := cd_mul w hb hv
  have gx := op_reassociate w (aq_comm w bg (cd_axis w hg)) bv (am_compose w bg gv bx)
  have va' := am_move w bv am_refl am_refl ((am_cancel w ng gx ga).mpr am_refl)
  have va : CountDvd Q e o v a := ⟨b,hb,aq_comm w va' (cd_axis w hv)⟩
  obtain ⟨i,ri⟩ := op_local_factor w hr rk hv va
  exact ⟨i,v,ri,va',va,gv⟩

/-- The product of a power of three and a power of an odd
    prime has the same return as one modulo two. -/
theorem op_tri_odd (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (hr : CountPrime Q e o r) (odd : ¬ CountDvd Q e o d r)
    (tl : rpow_at Q e o t l g) (rk : rpow_at Q e o r k a)
    (ga : am_mul Q e o g a u) : ¬ CountDvd Q e o d u := by
  have one := count_one w
  have hd := rc_succ one two
  have nd := roc_live w one two
  have te := residue_symm (residue_add_multiple w one hd nd one
    (am_one_right w (cd_axis w hd)) (an_swap w three))
  have ge := op_period_raise w hd nd te tl
  have ae := op_period_raise w hd nd (op_odd w two hr.1 odd) rk
  intro du
  obtain ⟨v,hv,dv⟩ := residue_dvd_transport w hd (residue_mul w hd nd ge ae ga am_one_left) du
  exact am_one_live w (rc_injective w two ((an_group w).reversible.toProbeSum.zero
    (ra_origin w) e).1 (factor_one w hd hv dv).1)

#print axioms op_tri_quotient
#print axioms op_tri_odd
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
