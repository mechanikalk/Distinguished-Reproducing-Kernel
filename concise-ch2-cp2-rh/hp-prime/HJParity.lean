import HJCycle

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

/-- A recovered count is either a double or a double plus the unit. -/
theorem hj_parity (w : rw_marked Q e o f M D P) (count : rc_count Q e o a) :
    ∃ k b, rc_count Q e o k ∧ IntrinsicSum Q k k b ∧
      (SameRow Q b a ∨ IntrinsicSum Q b e a) := by
  refine rc_induct count (fun a => ∃ k b, rc_count Q e o k ∧ IntrinsicSum Q k k b ∧
    (SameRow Q b a ∨ IntrinsicSum Q b e a)) ?_ ?_
  · intro x xo
    exact ⟨o,o,rc_null am_refl,((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1,
      .inl (am_rev xo)⟩
  rintro x y _ ⟨k,b,hk,kk,bx|bx⟩ xy
  · exact ⟨k,b,hk,kk,.inr ((ag_rows w bx am_refl am_refl).mpr xy)⟩
  obtain ⟨j,kj⟩ := (an_group w).reversible.toProbeSum.total k e
  have jk := an_swap w ((rc_add_step w kj kk).mpr bx)
  exact ⟨j,y,rc_succ hk kj,(rc_add_step w kj jk).mpr xy,.inl am_refl⟩

/-- A trace at one name fixes the trace row at every attained name of the same row. -/
theorem hj_agree (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n) (dd : am_mul Q e o d d z)
    (pow : rpow_at Q e o p a x) (xy : SameRow Q x y)
    (first : ProbeTrace Q e o K L i d x t) (other : ProbeTrace Q e o K L i d y b) :
    SameRow Q t b := by
  obtain ⟨u,h,v,g,one,ug⟩ := first
  obtain ⟨U,H,V,G,two,UG⟩ := other
  have assoc : Associate Q e o i x y := ⟨e,unit_one w hi,am_move w am_one_left am_refl am_refl xy⟩
  obtain ⟨uu,_,_,gg⟩ := hj_unique w k' l' hi hp pn dd pow x y u h v g U H V G
    (associate_self w hi x) assoc one two
  exact (an_group w).single ((ag_rows w uu gg am_refl).mp ug) UG

/-- At a first trace zero every other power is excluded. The only
    counting predicate used here is the recovered successor closure. -/
theorem hj_odd (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n) (dd : am_mul Q e o d d z)
    (lead : ProbeTrace Q e o K L i d p o) (pow : rpow_at Q e o p a x) :
    ProbeTrace Q e o K L i d x o ↔
      ∃ k b, rc_count Q e o k ∧ IntrinsicSum Q k k b ∧ IntrinsicSum Q b e a := by
  obtain ⟨u,nu,_⟩ := (an_group w).inverse n
  have rp := gaussian_axis w hp.1
  constructor
  · intro blank
    obtain ⟨k,b,hk,kk,alt⟩ := hj_parity w (rpow_count pow)
    rcases alt with ba|ba
    · obtain ⟨v,_,kv,_⟩ := rpow_total w rp hk
      obtain ⟨y,_,_,t,vy,_,_,_,nt,even,_⟩ := hj_cycle w k' l' hi hp pn dd lead nu kv
      have by' := rpow_add w kv kv kk vy
      exact (nt (hj_agree w k' l' hi hp pn dd by' (rpow_congr w by' pow am_refl ba) even blank)).elim
    exact ⟨k,b,hk,kk,ba⟩
  rintro ⟨k,b,hk,kk,ba⟩
  obtain ⟨v,_,kv,_⟩ := rpow_total w rp hk
  obtain ⟨y,m,_,_,vy,py,_,_,_,_,odd⟩ := hj_cycle w k' l' hi hp pn dd lead nu kv
  have am := rpow_succ (rpow_add w kv kv kk vy) ba py
  have na : ¬ SameRow Q a o := by
    intro ao
    exact am_one_live w (ro_proper w (roc_nonnegative w (count_add w hk hk kk)) (ro_unit w).1
      ((ag_rows w am_refl am_refl ao).mp ba)).2
  obtain ⟨t,path,_⟩ := hj_trace_total w k' l' hi hp pn dd pow na
  have eq := hj_agree w k' l' hi hp pn dd pow (rpow_congr w pow am am_refl am_refl) path odd
  obtain ⟨U,H,V,G,walk,UG⟩ := path
  exact ⟨U,H,V,G,walk,(ag_rows w am_refl am_refl eq).mp UG⟩

#print axioms hj_parity
#print axioms hj_agree
#print axioms hj_odd
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
