import OPMinusPower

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

/-- Every prime has remainder zero modulo the unit. With this choice
    the earlier pair removal tests every prime. Each removed pair
    contributes one factor to the root on the return from descent. -/
theorem op_all_pairs (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (pairs : ∀ q j, CountPrime Q e o q → CountMultiplicity Q e o q n j → CountDvd Q e o d j) :
    ∃ y, rc_count Q e o y ∧ am_mul Q e o y y n := by
  have test : EvenMultiplicities Q e o o e n := by
    intro q j hq _ tj
    obtain ⟨k,hk,dk⟩ := pairs q j hq tj
    exact ⟨k,hk,ad_right w (an_group w) two am_one_left am_one_left dk⟩
  refine row_count_descent w (fun x => (¬ SameRow Q x o) →
    EvenMultiplicities Q e o o e x → ∃ y, rc_count Q e o y ∧ am_mul Q e o y y x) ?_ hn nn test
  intro x hx ih nx check
  rcases hs_row_cases w x e with xe|ne
  · exact ⟨e,count_one w,am_move w am_one_left am_refl am_refl (am_rev xe)⟩
  obtain ⟨p,hp,a,ha,pa⟩ := count_prime_factor w hx nx ne
  have na : ¬ SameRow Q a o := fun ao => nx ((am_zero w pa).mpr (.inr ao))
  have po : CongruentCount Q e o e p o := residue_symm
    (residue_add_multiple w (rc_null am_refl) (count_one w) (am_one_live w) hp.1
      am_one_left ((an_group w).reversible.toProbeSum.zero (ra_origin w) p).1)
  obtain ⟨b,hb,pb⟩ := even_multiplicities_repeat w hp po ha na pa check
  have nb : ¬ SameRow Q b o := fun bo => na ((am_zero w pb).mpr (.inr bo))
  obtain ⟨y,hy,yy⟩ := ih b hb (norm_pair_drop w hp hb nx pb pa) nb
    (even_multiplicities_pair w hp pb pa check)
  obtain ⟨s,_,pp⟩ := cd_mul w hp.1 hp.1
  obtain ⟨z,hz,py⟩ := cd_mul w hp.1 hy
  exact ⟨z,hz,aq_quad w pp yy py py (am_compose w pp pb pa)⟩

#print axioms op_all_pairs
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
