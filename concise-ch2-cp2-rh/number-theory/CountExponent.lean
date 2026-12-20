import CountMultiplicity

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

/-- A repeated factor supplies its exponent at every name of the prime
    and zero at every other row. -/
theorem multiplicity_power (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (pk : rpow_at Q e o p k d) (q : X) :
    (SameRow Q p q → CountMultiplicity Q e o q d k) ∧
    ((¬ SameRow Q p q) → CountMultiplicity Q e o q d o) := by
  refine pk.2 (fun j a => (SameRow Q p q → CountMultiplicity Q e o q a j) ∧
    ((¬ SameRow Q p q) → CountMultiplicity Q e o q a o)) ?_ ?_
  · exact fun _ _ jo ae => ⟨fun _ => tally_start ae jo,fun _ => tally_start ae am_refl⟩
  intro j l a b ih jl pa
  have oo := ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1
  exact ⟨fun pq => tally_push w hp (.inl ⟨pq,am_refl⟩) (ih.1 pq) pa jl,
    fun np => tally_push w hp (.inr ⟨np,am_refl⟩) (ih.2 np) pa oo⟩

theorem multiplicity_move (w : rw_marked Q e o f M D P)
    (tx : CountMultiplicity Q e o p x n) (pq : SameRow Q p q) :
    CountMultiplicity Q e o q x n := by
  refine tally_induct w tx (CountMultiplicity Q e o q) (fun _ _ => tally_start) ?_
  intro a b c i u v ha hit _ ih ab iu
  have h : PrimeHit Q e o q a u := by
    rcases hit with ⟨ap,ue⟩|⟨nap,uo⟩
    · exact .inl ⟨am_trans ap pq,ue⟩
    exact .inr ⟨fun aq => nap (am_trans aq (am_rev pq)),uo⟩
  exact tally_push w ha h ih ab iu

theorem multiplicity_power_test (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (tx : CountMultiplicity Q e o p x n) (pk : rpow_at Q e o p k d) :
    CountDvd Q e o d x ↔ Within Q e o k n := by
  have td := (multiplicity_power w hp pk p).1 am_refl
  obtain ⟨hd,nd⟩ := tally_input w td
  obtain ⟨hx,nx⟩ := tally_input w tx
  refine ⟨fun div => multiplicity_forward w div p k n hp td tx,?_⟩
  intro kn
  apply (multiplicity_order w hd nd hx nx).mpr
  intro q j l hq tj tl
  have agree : ∀ r s, CountMultiplicity Q e o q d r → CountMultiplicity Q e o q d s →
      SameRow Q r s := fun _ _ => tally_unique w (hit_weight w q)
  rcases hs_row_cases w p q with pq|np
  · have kj := agree k j ((multiplicity_power w hp pk q).1 pq) tj
    have nl := tally_unique w (hit_weight w q) (multiplicity_move w tx pq) tl
    obtain ⟨a,ha,ka⟩ := kn
    exact ⟨a,ha,(ag_rows w kj am_refl nl).mp ka⟩
  have oj := agree o j ((multiplicity_power w hp pk q).2 np) tj
  exact ⟨l,tally_output w (hit_weight w q) tl,
    (ag_rows w oj am_refl am_refl).mp (((an_group w).reversible.toProbeSum.zero (ra_origin w) l).1)⟩

theorem count_bound_antisymm (w : rw_marked Q e o f M D P)
    (xy : Within Q e o x y) (yx : Within Q e o y x) : SameRow Q x y := by
  obtain ⟨a,ha,xa⟩ := xy
  obtain ⟨b,hb,yb⟩ := yx
  have g := an_group w
  obtain ⟨t,ab⟩ := g.reversible.toProbeSum.total a b
  have to' := g.cancel (az_rotate w xa ab yb) (g.reversible.toProbeSum.zero (ra_origin w) x).2 am_refl
  have ao := (ro_proper w (roc_nonnegative w ha) (roc_nonnegative w hb)
    ((ag_rows w am_refl am_refl to').mp ab)).1
  exact (rc_add_zero w ao).mp xa

/-- Characterize the same number by the entire divisibility test against
    powers of the prime. The maximum must be attained. -/
def GreatestPower (Q : X → X → Prop) (e o p x n : X) : Prop :=
  (∃ d, rpow_at Q e o p n d ∧ CountDvd Q e o d x) ∧
    ∀ k a, rpow_at Q e o p k a → CountDvd Q e o a x → Within Q e o k n

theorem multiplicity_greatest (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (t : CountMultiplicity Q e o p x n) :
    GreatestPower Q e o p x n := by
  obtain ⟨d,_,pn,_⟩ := rpow_total w (cd_axis w hp.1) (tally_output w (hit_weight w p) t)
  exact ⟨⟨d,pn,(multiplicity_power_test w hp t pn).mpr
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩⟩,
    fun _ _ pk => (multiplicity_power_test w hp t pk).mp⟩

theorem multiplicity_iff (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o) :
    CountMultiplicity Q e o p x n ↔ GreatestPower Q e o p x n := by
  refine ⟨multiplicity_greatest w hp,?_⟩
  rintro ⟨⟨d,pn,dx⟩,top⟩
  obtain ⟨m,tm⟩ := tally_exists w (hit_weight w p) hx nx
  obtain ⟨⟨a,pm,ax⟩,maximal⟩ := multiplicity_greatest w hp tm
  exact tally_move w tm am_refl (count_bound_antisymm w (top m a pm ax) (maximal n d pn dx))

/-- The exponent at the greatest common divisor is the lesser of the
    input exponents, expressed by its entire lower interval. -/
theorem multiplicity_gcd (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (gcd : CountGCD Q e o x y g)
    (tx : CountMultiplicity Q e o p x n) (ty : CountMultiplicity Q e o p y m)
    (tg : CountMultiplicity Q e o p g j) (hk : rc_count Q e o k) :
    Within Q e o k j ↔ Within Q e o k n ∧ Within Q e o k m := by
  obtain ⟨d,_,pk,_⟩ := rpow_total w (cd_axis w hp.1) hk
  have test := multiplicity_power_test w hp tg pk
  have left := multiplicity_power_test w hp tx pk
  have right := multiplicity_power_test w hp ty pk
  have hd := (tally_input w ((multiplicity_power w hp pk p).1 am_refl)).1
  exact ⟨fun h => ⟨left.mp (cd_trans w (test.mpr h) gcd.2.1),
    right.mp (cd_trans w (test.mpr h) gcd.2.2.1)⟩,
    fun h => test.mp (count_greatest w gcd hd (left.mpr h.1) (right.mpr h.2))⟩

#print axioms multiplicity_power
#print axioms multiplicity_move
#print axioms multiplicity_power_test
#print axioms count_bound_antisymm
#print axioms GreatestPower
#print axioms multiplicity_greatest
#print axioms multiplicity_iff
#print axioms multiplicity_gcd
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
