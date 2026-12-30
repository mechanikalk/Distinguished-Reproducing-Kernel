import AbcLiftLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g i j m n x y : X}

/-- A single exponent returns every unit to the unit row modulo each
    positive count through m. No least exponent is specified. -/
def AbcFoldPeriod (Q : X → X → Prop) (e o m d : X) : Prop :=
  ∀ n x y, rc_count Q e o n → (¬ SameRow Q n o) → Within Q e o n m →
    rc_count Q e o x → CountCoprime Q e o n x → rpow_at Q e o x d y →
    CongruentCount Q e o n y e

/-- A common divisor of the modulus and a power of x cannot have a
    prime factor. The resulting inverse cancels that power even when
    the modulus is composite. -/
theorem abc_fold_period_cancel (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (hx : rc_count Q e o x)
    (cop : CountCoprime Q e o n x) (xi : rpow_at Q e o x i a)
    (hc : rc_count Q e o c) (ac : am_mul Q e o a c b)
    (ab : CongruentCount Q e o n a b) : CongruentCount Q e o n c e := by
  have ha := abc_power_count w hx xi
  have hb := count_mul w ha hc ac
  have unit : CountCoprime Q e o a n := by
    intro u hu ua un
    refine (hs_row_cases w u e).resolve_right ?_
    intro ne
    have nu : ¬ SameRow Q u o := by
      obtain ⟨_,_,uk⟩ := un
      exact fun uo => nn ((am_zero w uk).mpr (.inl uo))
    obtain ⟨p,hp,pu⟩ := count_prime_factor w hu nu ne
    exact hp.2.2.1 (cop p hp.1 (cd_trans w pu un)
      (abc_prime_of_power w hp hx xi (cd_trans w pu ua)))
  obtain ⟨v,hv,t,av,te⟩ := count_inverse w ha hn nn unit
  obtain ⟨s,_,vb⟩ := cd_mul w hv hb
  have tc := am_compose w (aq_comm w av (cd_axis w hv)) ac vb
  have sc := residue_mul_right w hn nn te hc tc am_one_left
  have ts := residue_mul_right w hn nn ab hv av (aq_comm w vb (cd_axis w hb))
  exact residue_trans w hn (residue_symm sc) (residue_trans w hn (residue_symm ts) te)

/-- Two equal remainders at distinct indices give a return at their
    positive gap, and hence at every multiple of that gap. -/
theorem abc_fold_period_gap (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (hx : rc_count Q e o x)
    (cop : CountCoprime Q e o n x) (xd : rpow_at Q e o x d y)
    (all : ∀ u, rc_count Q e o u → (¬ SameRow Q u o) →
      Within Q e o u n → CountDvd Q e o u d)
    (miss : ¬ CongruentCount Q e o n y e)
    (xi : rpow_at Q e o x i a) (xj : rpow_at Q e o x j b)
    (jn : Within Q e o j n) (hg : rc_count Q e o g) (ig : IntrinsicSum Q i g j)
    (ab : CongruentCount Q e o n a b) : SameRow Q i j := by
  rcases hs_row_cases w g o with go|ng
  · exact (rc_add_zero w go).mp ig
  obtain ⟨k,hk,gk⟩ := all g hg ng (within_trans w ⟨i,rpow_count xi,an_swap w ig⟩ jn)
  obtain ⟨c,_,xg,_⟩ := rpow_total w (cd_axis w hx) hg
  have ce := abc_fold_period_cancel w hn nn hx cop xi (abc_power_count w hx xg)
    ((rpow_add_iff w xi xg ig).mp xj) ab
  obtain ⟨u,_,ck,_⟩ := rpow_total w (rpow_axis w xg) hk
  have cy := rpow_move w ck am_refl am_refl (rpow_unique w (abc_power_iterate w xg ck gk) xd)
  refine (miss ?_).elim
  refine rpow_induct cy (fun _ v => CongruentCount Q e o n v e) ?_ ?_
  · intro _ _ _ ve
    exact residue_symm (residue_of_row w hn nn (count_one w) (am_rev ve))
  intro _ _ _ _ _ ih _ cv
  exact residue_mul w hn nn ce ih cv am_one_left

/-- Fix the common multiple before choosing a modulus or a unit.
    If the return failed, the powers indexed from zero through n
    would give n+1 distinct remainders below n. -/
theorem abc_fold_period (w : rw_marked Q e o f M D P) (hm : rc_count Q e o m) :
    ∃ d, rc_count Q e o d ∧ (¬ SameRow Q d o) ∧ AbcFoldPeriod Q e o m d := by
  obtain ⟨d,hd,nd,div⟩ := count_common_multiple w hm
  refine ⟨d,hd,nd,?_⟩
  intro n x y hn nn nm hx cop xd
  have all : ∀ u, rc_count Q e o u → (¬ SameRow Q u o) →
      Within Q e o u n → CountDvd Q e o u d :=
    fun u hu nu un => div u hu nu (within_trans w un nm)
  obtain ⟨q,r,yr⟩ := residue_exists w (abc_power_count w hx xd) hn nn
  obtain ⟨p,s,es⟩ := residue_exists w (count_one w) hn nn
  refine ⟨q,p,s,residue_move w yr ?_,es⟩
  refine (hs_row_cases w r s).resolve_right ?_
  intro rs
  have miss : ¬ CongruentCount Q e o n y e := by
    rintro ⟨_,_,_,yu,eu⟩
    exact rs (am_trans (residue_unique w hn yr yu).2 (residue_unique w hn eu es).2)
  obtain ⟨N,nN⟩ := (an_group w).reversible.toProbeSum.total n e
  let R := fun i t => Within Q e o i n ∧
    ∃ a v, rpow_at Q e o x i a ∧ CountDivision Q e o n a v t
  have less : Smaller Q e o n N := ⟨e,count_one w,am_one_live w,nN⟩
  refine read_no_back w less (abc_pigeon w (R := R) (rc_succ hn nN) hn ?_ ?_)
  · intro i hi iN
    obtain ⟨a,_,xi,_⟩ := rpow_total w (cd_axis w hx) hi
    obtain ⟨u,t,at'⟩ := residue_exists w (abc_power_count w hx xi) hn nn
    exact ⟨t,at'.2.1,at'.2.2.1,abc_radix_previous w nN iN,a,u,xi,at'⟩
  rintro i j t u ⟨inn,a,v,xi,at'⟩ ⟨jn,b,z,xj,bu⟩ tu
  have ab : CongruentCount Q e o n a b := ⟨v,z,u,residue_move w at' tu,bu⟩
  rcases rc_distance w (rpow_count xi) (rpow_count xj) with ⟨g,hg,ig|jg⟩
  · exact abc_fold_period_gap w hn nn hx cop xd all miss xi xj jn hg ig ab
  exact am_rev (abc_fold_period_gap w hn nn hx cop xd all miss xj xi inn hg jg (residue_symm ab))

#print axioms AbcFoldPeriod
#print axioms abc_fold_period_cancel
#print axioms abc_fold_period_gap
#print axioms abc_fold_period
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
