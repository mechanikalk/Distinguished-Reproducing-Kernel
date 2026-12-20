import OPFactors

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

theorem op_bound (w : rw_marked Q e o f M D P) (hr : rc_count Q e o r) (hx : rc_count Q e o x) :
    Within Q e o r x ∨ Smaller Q e o x r := by
  rcases rc_distance w hr hx with ⟨k,hk,rk|xk⟩
  · exact .inl ⟨k,hk,rk⟩
  rcases hs_row_cases w k o with ko|nk
  · exact .inl ⟨o,rc_null am_refl,
      (rc_add_zero w am_refl).mpr (am_rev ((rc_add_zero w ko).mp xk))⟩
  exact .inr ⟨k,hk,nk,xk⟩

/-- If both factors exceed x, their product would have to exceed
    the square by at least two positive summands. -/
theorem op_small (w : rw_marked Q e o f M D P) (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e b)
    (hr : rc_count Q e o r) (hs : rc_count Q e o s) (rs : am_mul Q e o r s b) :
    Within Q e o r x ∨ Within Q e o s x := by
  rcases op_bound w hr hx with le|⟨u,hu,nu,xu⟩
  · exact .inl le
  rcases op_bound w hs hx with le|⟨v,hv,nv,xv⟩
  · exact .inr le
  obtain ⟨y,hy,yv⟩ := cd_mul w hx hv
  obtain ⟨z,hz,zs⟩ := cd_mul w hu hs
  obtain ⟨t,_,xs⟩ := cd_mul w hx hs
  have g := an_group w
  have ay := ag_distrib w xv xx yv xs
  have tz := ad_right w g xu xs zs rs
  obtain ⟨k,yz⟩ := g.reversible.toProbeSum.total y z
  have ke := g.cancel (az_rotate w ay yz tz) ae am_refl
  have ns : ¬ SameRow Q s o := fun so => nx
    (ro_proper w (roc_nonnegative w hx) (roc_nonnegative w hv)
      ((ag_rows w am_refl am_refl so).mp xv)).1
  rcases count_partition w hy hz ((ag_rows w am_refl am_refl ke).mp yz) with ⟨yo,_⟩|⟨_,zo⟩
  · exact (((am_zero w yv).mp yo).elim nx nv).elim
  exact (((am_zero w zs).mp zo).elim nu ns).elim

/-- The cutoff moves with the input. The positive input condition
    excludes the unit value of the polynomial at the origin. -/
theorem op_sieve (w : rw_marked Q e o f M D P) (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e b) :
    CountPrime Q e o b ↔
      ∀ p, CountPrime Q e o p → Within Q e o p x → ¬ CountDvd Q e o p b := by
  have ha := count_mul w hx hx xx
  have hb := rc_succ ha ae
  have nb := roc_live w ha ae
  have na : ¬ SameRow Q a o := fun ao => ((am_zero w xx).mp ao).elim nx nx
  have ub : ¬ SameRow Q b e := fun be => na
    (rc_injective w ae ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 be)
  constructor
  · rintro prime p hp px ⟨k,hk,pk⟩
    have ke := (prime.2.2.2 p k hp.1 hk pk).resolve_left hp.2.2.1
    have bp := am_congr w pk (am_one_right w (cd_axis w hp.1)) am_refl ke
    obtain ⟨t,ht,pt⟩ := within_trans w px (count_square_bound w hx xx)
    exact read_no_back w ⟨e,count_one w,am_one_live w,ae⟩
      ⟨t,ht,(ag_rows w (am_rev bp) am_refl am_refl).mp pt⟩
  intro clear
  have ban : ∀ r, rc_count Q e o r → (¬ SameRow Q r e) →
      CountDvd Q e o r b → Within Q e o r x → False := by
    rintro r hr ur rb rx
    have nr : ¬ SameRow Q r o := by
      obtain ⟨_,_,prod⟩ := rb
      exact fun ro => nb ((am_zero w prod).mpr (.inl ro))
    obtain ⟨p,hp,pr⟩ := count_prime_factor w hr nr ur
    exact clear p hp (within_trans w (divisor_within w hp.1 nr pr) rx) (cd_trans w pr rb)
  rcases count_split w hb nb ub with prime|⟨r,s,hr,hs,rs,ur,us⟩
  · exact prime
  exact ((op_small w hx nx xx ae hr hs rs).elim
    (ban r hr ur ⟨s,hs,rs⟩)
    (ban s hs us ⟨r,hr,aq_comm w rs (cd_axis w hs)⟩)).elim

#print axioms op_bound
#print axioms op_small
#print axioms op_sieve
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
