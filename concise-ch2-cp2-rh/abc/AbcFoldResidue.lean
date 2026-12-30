import AbcFoldQuotient
import AbcFoldRoots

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

variable {H E : X}

/-- The quotient of the two differences reads as the degree at
    every modulus that divides the gap and reads the lower root as one. -/
theorem abc_fold_residue (w : rw_marked Q e o f M D P)
    (base : AbcPoint Q e o u g v n r) (out : AbcPoint Q e o x y z m s)
    (ux : rpow_at Q e o u d x) (vz : rpow_at Q e o v d z)
    (hd : rc_count Q e o d) (hq : rc_count Q e o q) (gq : am_mul Q e o g q y)
    (hi : rc_count Q e o i) (ni : ¬ SameRow Q i o)
    (ue : CongruentCount Q e o i u e) (ig : CountDvd Q e o i g) :
    CongruentCount Q e o i q d := by
  obtain ⟨a,_,uq⟩ := cd_mul w base.1 hq
  obtain ⟨b,_,dx⟩ := cd_mul w hd out.1
  have ab := abc_fold_quotient w base.1 base.2.1 base.2.2.2.1 base.2.2.2.2.2.1 ux vz
    out.2.2.2.2.2.1 hq gq uq dx hi ni ig
  have aq := residue_mul_right w hi ni ue hq uq am_one_left
  have ee : rpow_at Q e o e d e :=
    hd (fun j => rpow_at Q e o e j e)
      (fun _ jo => rpow_null am_unit jo am_refl)
      (fun _ _ prev step => rpow_succ prev step am_one_left)
  have xe := abc_fold_modpow w hi ni ue ux ee
  have bd := residue_mul_right w hi ni xe hd (aq_comm w dx (cd_axis w out.1)) am_one_left
  exact residue_trans w hi (residue_symm aq) (residue_trans w hi ab bd)

/-- The cutoff d² permits the test at di for each i through d.
    Cancel d in di ∣ q − d to get i ∣ E − 1. -/
theorem abc_fold_normal (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (dd : am_mul Q e o d d H)
    (nq : ¬ SameRow Q q o)
    (all : ∀ i, rc_count Q e o i → (¬ SameRow Q i o) → Within Q e o i H →
      CongruentCount Q e o i q d) :
    ∃ E, rc_count Q e o E ∧ (¬ SameRow Q E o) ∧ am_mul Q e o d E q ∧
      ∀ i, rc_count Q e o i → (¬ SameRow Q i o) → Within Q e o i d →
        CongruentCount Q e o i E e := by
  have qd := all d hd nd (count_square_bound w hd dd)
  obtain ⟨E,hE,dE⟩ := residue_dvd_transport w hd (residue_symm qd) (cd_self w hd)
  have nE : ¬ SameRow Q E o := fun Eo => nq ((am_zero w dE).mpr (.inr Eo))
  refine ⟨E,hE,nE,dE,?_⟩
  intro i hi ni low
  obtain ⟨a,ha,di⟩ := cd_mul w hd hi
  have ad := all a ha (aq_live w di nd ni) (abc_mul_mono w hd hd (abc_within_self w d) low di dd)
  obtain ⟨b,hb,be⟩ := (rc_cases hE).resolve_left nE
  obtain ⟨c,hc,db⟩ := cd_mul w hd hb
  have dc := ag_distrib w (an_swap w be) (am_one_right w (cd_axis w hd)) db dE
  have ac := residue_gap_dvd w ha hc dc (residue_symm ad)
  obtain ⟨l,hl,il⟩ := abc_dvd_cancel w nd di db ac hi
  exact residue_symm (residue_add_multiple w (count_one w) hi ni hl il (an_swap w be))

#print axioms abc_fold_residue
#print axioms abc_fold_normal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
