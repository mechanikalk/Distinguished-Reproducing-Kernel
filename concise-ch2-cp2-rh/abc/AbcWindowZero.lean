import AbcDirectLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f n t r s x y L : X}

/-- The attained power at multiplicity j divides n, so j < p^j ≤ n.
    Thus every t covering n covers all its multiplicities at once. -/
theorem abc_window_cap (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (nt : Within Q e o n t) :
    AbcCap Q e o n t := by
  intro p j hp tj
  obtain ⟨a,pj,div⟩ := (multiplicity_greatest w hp tj).1
  have an' := divisor_within w (abc_power_count w hp.1 pj) nn div
  obtain ⟨g,hg,_,jg⟩ := (abc_order w hn (rpow_count pj)).resolve_left fun nj =>
    read_no_back w (abc_occurrence_growth w hp pj) (within_trans w an' nj)
  exact within_trans w ⟨g,hg,jg⟩ nt

/-- The zero residue test for s^t asks whether every distinct
    prime of n already divides s. -/
theorem abc_window_zero (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (nt : Within Q e o n t)
    (hs : rc_count Q e o s) (sx : rpow_at Q e o s t x)
    (rad : AbcRadical Q e o n r) : CountDvd Q e o n x ↔ CountDvd Q e o r s :=
  abc_groups_cap_test w hn nn rad (abc_window_cap w hn nn nt) s x hs sx

/-- The common period sends every unit to one. Conversely, any
    common divisor of n and s would divide both s^t and its predecessor. -/
theorem abc_window_unit (w : rw_marked Q e o f M D P)
    (per : AbcFoldPeriod Q e o L t) (hn : rc_count Q e o n)
    (nn : ¬ SameRow Q n o) (nL : Within Q e o n L)
    (hs : rc_count Q e o s) (sx : rpow_at Q e o s t x)
    (yx : IntrinsicSum Q e y x) (hy : rc_count Q e o y) (live : ¬ SameRow Q t o) :
    CountDvd Q e o n y ↔ CountCoprime Q e o n s := by
  constructor
  · intro ny d hd dn ds
    have dx := cd_trans w ds (abc_fold_divides w hs live sx)
    obtain ⟨u,hu,du⟩ := cd_diff w hd (count_one w) (cd_trans w dn ny) dx (an_swap w yx)
    exact (factor_one w hd hu du).1
  intro cop
  exact residue_gap_dvd w hn hy yx (residue_symm (per n s x hn nn nL hs cop sx))

#print axioms abc_window_cap
#print axioms abc_window_zero
#print axioms abc_window_unit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
