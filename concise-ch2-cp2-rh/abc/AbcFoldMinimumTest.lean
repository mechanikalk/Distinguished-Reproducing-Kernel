import AbcFoldPeriod

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b d m n x y : X}

/-- Test all counts through m for a property whose tests depend only
    on rows. A failing test beyond m cannot invalidate the scan. -/
theorem abc_fold_minimum_scan (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (S : X → Prop)
    (move : ∀ x y, SameRow Q x y → S x → S y)
    (test : ∀ x, rc_count Q e o x → S x ∨ ¬ S x) :
    (∀ x, rc_count Q e o x → Within Q e o x m → S x) ∨
      ¬ (∀ x, rc_count Q e o x → Within Q e o x m → S x) := by
  let G := ∀ x, rc_count Q e o x → Within Q e o x m → S x
  let T := fun x => Within Q e o x m → S x
  have carry : ∀ x y, SameRow Q x y → T x → T y := by
    rintro x y xy valid ⟨u,hu,yu⟩
    exact move x y xy (valid ⟨u,hu,(ag_rows w xy am_refl am_refl).mpr yu⟩)
  have probe : ∀ x, rc_count Q e o x → (¬ G) ∨ T x := by
    intro x hx
    rcases abc_order w hx hm with xm|mx
    · rcases test x hx with hit|miss
      · exact .inr (fun _ => hit)
      exact .inl (fun all => miss (all x hx xm))
    exact .inr (fun xm => (read_no_back w mx xm).elim)
  rcases cd_scan w hm (¬ G) T carry probe with miss|all
  · exact .inr miss
  exact .inl (fun x hx xm => all x hx xm xm)

/-- Changing the name of a modulus leaves the shared remainder intact. -/
theorem abc_fold_minimum_move (w : rw_marked Q e o f M D P)
    (nm : SameRow Q n m) (same : CongruentCount Q e o n x y) :
    CongruentCount Q e o m x y := by
  have move : ∀ a q r, CountDivision Q e o n a q r → CountDivision Q e o m a q r := by
    rintro a q r ⟨hq,hr,⟨u,hu,nu,ru⟩,t,nq,tr⟩
    exact ⟨hq,hr,⟨u,hu,nu,(ag_rows w am_refl am_refl nm).mp ru⟩,t,
      am_move w nq nm am_refl am_refl,tr⟩
  obtain ⟨q,t,r,xr,yr⟩ := same
  exact ⟨q,t,r,move x q r xr,move y t r yr⟩

/-- A gcd test excludes the nonunits. At a unit compare the two
    remainders once, then use uniqueness for every output row. -/
theorem abc_fold_minimum_residue (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (hd : rc_count Q e o d) (hx : rc_count Q e o x) :
    (CountCoprime Q e o n x → ∀ y, rpow_at Q e o x d y → CongruentCount Q e o n y e) ∨
      ¬ (CountCoprime Q e o n x → ∀ y, rpow_at Q e o x d y → CongruentCount Q e o n y e) := by
  obtain ⟨g,gcd⟩ := count_gcd w hn hx
  rcases hs_row_cases w g e with ge|ne
  · have cop : CountCoprime Q e o n x := by
      intro u hu un ux
      obtain ⟨v,hv,uv⟩ := count_greatest w gcd hu un ux
      exact (factor_one w hu hv (am_move w uv am_refl am_refl ge)).1
    obtain ⟨y,_,xd,_⟩ := rpow_total w (cd_axis w hx) hd
    obtain ⟨q,r,yr⟩ := residue_exists w (abc_power_count w hx xd) hn nn
    obtain ⟨t,s,es⟩ := residue_exists w (count_one w) hn nn
    rcases hs_row_cases w r s with rs|miss
    · left
      intro _ z xz
      exact residue_trans w hn
        (residue_of_row w hn nn (abc_power_count w hx xz) (rpow_unique w xz xd))
        ⟨q,t,s,residue_move w yr rs,es⟩
    right
    intro hit
    obtain ⟨_,_,_,yu,eu⟩ := hit cop y xd
    exact miss (am_trans (residue_unique w hn yr yu).2 (residue_unique w hn eu es).2)
  exact .inl (fun cop => (ne (cop g gcd.1 gcd.2.1 gcd.2.2.1)).elim)

/-- It suffices to check the rows through n. Every unit reduces to
    another unit in that range, and powers respect shared remainders. -/
theorem abc_fold_minimum_modulus (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (hd : rc_count Q e o d) :
    (∀ x y, rc_count Q e o x → CountCoprime Q e o n x → rpow_at Q e o x d y →
      CongruentCount Q e o n y e) ∨
    ¬ (∀ x y, rc_count Q e o x → CountCoprime Q e o n x → rpow_at Q e o x d y →
      CongruentCount Q e o n y e) := by
  let S := fun x => CountCoprime Q e o n x → ∀ y, rpow_at Q e o x d y →
    CongruentCount Q e o n y e
  have carry : ∀ x z, SameRow Q x z → S x → S z := by
    intro x z xz hit cop y zd
    exact hit (fun u hu un ux => cop u hu un (cd_move w ux am_refl xz)) y
      (rpow_move w zd (am_rev xz) am_refl am_refl)
  rcases abc_fold_minimum_scan w hn S carry
      (fun _ hx => abc_fold_minimum_residue w hn nn hd hx) with all|miss
  · left
    intro x y hx cop xd
    obtain ⟨q,r,hq,hr,⟨u,hu,_,ru⟩,p,nq,pr⟩ := residue_exists w hx hn nn
    have cr : CountCoprime Q e o n r := fun a ha an ar =>
      cop a ha an (cd_add w (cd_trans w an ⟨q,hq,nq⟩) ar pr)
    obtain ⟨z,_,rd,_⟩ := rpow_total w (cd_axis w hr) hd
    have rx := residue_add_multiple w hr hn nn hq nq (an_swap w pr)
    exact residue_trans w hn (abc_fold_modpow w hn nn (residue_symm rx) xd rd)
      (all r hr ⟨u,hu,ru⟩ cr z rd)
  exact .inr (fun hit => miss (fun x hx _ cop y xd => hit x y hx cop xd))

/-- The outer scan ranges over moduli, including the zero row where
    the positive modulus test is empty. -/
theorem abc_fold_minimum_decide (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (hd : rc_count Q e o d) :
    AbcFoldPeriod Q e o m d ∨ ¬ AbcFoldPeriod Q e o m d := by
  let S := fun n => (¬ SameRow Q n o) → ∀ x y, rc_count Q e o x →
    CountCoprime Q e o n x → rpow_at Q e o x d y → CongruentCount Q e o n y e
  have carry : ∀ n t, SameRow Q n t → S n → S t := by
    intro n t nt hit live x y hx cop xd
    exact abc_fold_minimum_move w nt (hit (fun no => live (am_trans (am_rev nt) no)) x y hx
      (fun a ha an ax => cop a ha (cd_move w an am_refl nt) ax) xd)
  have test : ∀ n, rc_count Q e o n → S n ∨ ¬ S n := by
    intro n hn
    rcases hs_row_cases w n o with no|nn
    · exact .inl (fun live => (live no).elim)
    rcases abc_fold_minimum_modulus w hn nn hd with ok|miss
    · exact .inl (fun _ => ok)
    exact .inr (fun hit => miss (hit nn))
  rcases abc_fold_minimum_scan w hm S carry test with all|miss
  · exact .inl (fun n x y hn nn nm => all n hn nm nn x y)
  exact .inr (fun hit => miss (fun n hn nm nn x y => hit n x y hn nn nm))

#print axioms abc_fold_minimum_scan
#print axioms abc_fold_minimum_move
#print axioms abc_fold_minimum_residue
#print axioms abc_fold_minimum_modulus
#print axioms abc_fold_minimum_decide
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
