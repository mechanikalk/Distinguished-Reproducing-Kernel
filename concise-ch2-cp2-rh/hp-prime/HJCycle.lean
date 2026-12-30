import HJRecurrence

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d g h i j k m n p q r u v x y z : X}

variable {K L : X → X → X → Prop}

/-- When the trace at the prime is zero, two more multiplications
    scale the previous trace by the additive inverse of the norm. -/
theorem hj_two (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n) (dd : am_mul Q e o d d z)
    (lead : ProbeTrace Q e o K L i d p o) (nu : IntrinsicSum Q n u o)
    (pow : rpow_at Q e o p a x) (px : am_mul Q e o p x y) (py : am_mul Q e o p y m)
    (first : ProbeTrace Q e o K L i d x t) (mid : ProbeTrace Q e o K L i d y b)
    (ut : am_mul Q e o u t c) : ProbeTrace Q e o K L i d m c := by
  obtain ⟨r,nt,_⟩ := am_total w (norm_pair_axis w pn).1 t
  exact (hj_recur w k' l' hi hp pn dd pow px py lead first mid nt am_zero_left).mpr
    (an_swap w (ad_right w (an_group w) nu nt ut am_zero_left))

/-- From the literal empty walk, build both traces at each recovered
    count. The even trace is twice a nonzero power of the negative norm.
    The odd trace is zero. -/
theorem hj_cycle (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n) (dd : am_mul Q e o d d z)
    (lead : ProbeTrace Q e o K L i d p o) (nu : IntrinsicSum Q n u o)
    (pow : rpow_at Q e o p a x) :
    ∃ y m r t, am_mul Q e o x x y ∧ am_mul Q e o p y m ∧
      rpow_at Q e o u a r ∧ IntrinsicSum Q r r t ∧ ¬ SameRow Q t o ∧
      ProbeTrace Q e o K L i d y t ∧ ProbeTrace Q e o K L i d m o := by
  have add := (an_group w).reversible.toProbeSum.total
  have rp := gaussian_axis w hp.1
  have ru := az_diff_axis w (norm_pair_axis w pn).1 (am_null w) nu
  have live : ¬ SameRow Q u o :=
    fun uo => hp.2.1 ((norm_zero w pn).mp ((rc_add_zero w uo).mp nu))
  refine rpow_induct pow (fun a x => ∃ y m r t, am_mul Q e o x x y ∧ am_mul Q e o p y m ∧
    rpow_at Q e o u a r ∧ IntrinsicSum Q r r t ∧ ¬ SameRow Q t o ∧
    ProbeTrace Q e o K L i d y t ∧ ProbeTrace Q e o K L i d m o) ?_ ?_
  · intro a x ao xe
    obtain ⟨t,ee⟩ := add e e
    have start : ProbeWalk Q e o K L i d e e o o e := fun _ seed _ => seed
    exact ⟨e,p,e,t,am_move w am_one_left (am_rev xe) (am_rev xe) am_refl,am_one_right w rp,
      rpow_null ru ao am_refl,ee,ri_two_live w ee,⟨e,o,o,e,start,ee⟩,lead⟩
  rintro b c v l prev ⟨y,m,r,t,vy,py,ur,rr,nt,even,odd⟩ bc pv
  obtain ⟨j,bb⟩ := add b b
  obtain ⟨k,jk⟩ := add j e
  have ypow := rpow_add w prev prev bb vy
  have mpow := rpow_succ ypow jk py
  obtain ⟨Y,pm,_⟩ := am_total w rp m
  obtain ⟨M',pY,_⟩ := am_total w rp Y
  obtain ⟨_,pp,_⟩ := am_total w rp p
  have ll := aq_quad w pp vy pv pv (am_compose w pp py pm)
  obtain ⟨R,uR,_⟩ := am_total w ru r
  obtain ⟨T,uT,_⟩ := am_total w ru t
  have even' := hj_two w k' l' hi hp pn dd lead nu ypow py pm even odd uT
  have odd' := hj_two w k' l' hi hp pn dd lead nu mpow pm pY odd even' (am_zero_right w ru)
  exact ⟨Y,M',R,T,ll,pY,rpow_succ ur bc uR,ag_distrib w rr uR uR uT,
    aq_live w uT live nt,even',odd'⟩

#print axioms hj_two
#print axioms hj_cycle
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
