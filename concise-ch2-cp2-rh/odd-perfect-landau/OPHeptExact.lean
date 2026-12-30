import OPHeptFinish

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f f' a b c d g h i j k l m n p q r s t u v x y z : X}

/-- An exact donor on the pure complement would force the
    mixed block and every remaining factor to return freely.
    Here F is the multiplier and E is the mixed length. -/
theorem op_hept_exact {F E H G B A : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (hf : CountPrime Q e o F) (he : CountPrime Q e o E) (ge : IntrinsicSum Q g e E)
    (dg : Within Q e o d g) (oe : ¬ CountDvd Q e o d E) (re : ¬ SameRow Q r E)
    (hr : CountPrime Q e o r) (rd : ¬ CountDvd Q e o r d)
    (pow : rpow_at Q e o r k a) (rr : am_mul Q e o r r p)
    (read : DivisorRead Q e o x c s) (sa : CountDvd Q e o s a)
    (hq : CountPrime Q e o q) (qt : rpow_at Q e o q E u) (qe : CongruentCount Q e o r u e)
    (tq : am_mul Q e o F q v) (xv : CongruentCount Q e o r x v) (tx : CountDvd Q e o F x)
    (odd : ¬ CountDvd Q e o d x)
    (rule : ∀ l, CountPrime Q e o l → CountDvd Q e o l x →
      ∃ g b n, rpow_at Q e o r g b ∧ IntrinsicSum Q r b n ∧ CongruentCount Q e o l n d)
    (rf : ¬ SameRow Q r F) (low : Within Q e o F q)
    (second : rpow_at Q e o q g y) (scan : DivisorRead Q e o y i z)
    (rh : rpow_at Q e o r h b) (fb : am_mul Q e o F b z) (rz : CountDvd Q e o r z)
    (yx : am_mul Q e o y x m) (th : am_mul Q e o F H m)
    (hg : rc_count Q e o G) (rg : CountDvd Q e o r G) (eg : IntrinsicSum Q e G H)
    (hs : rc_count Q e o B) (se : CongruentCount Q e o r B e)
    (rs : am_mul Q e o r B A) (gg : IntrinsicSum Q G G A) :
    ¬ OPExactDonor Q e o r x := by
  rintro ⟨z',j,a',f',v',hz,zx,tj,zj,power,br⟩
  have jd := op_hept_length w two three hf he ge hr rd pow read sa hq qt qe tq xv tx odd
    rule hz zx tj zj power br
  have zz := rpow_move w zj am_refl jd am_refl
  obtain ⟨n,hn,an',back,off⟩ := op_hept_rest w two three hf he ge hr rd pow rr read sa
    hq qt qe tq xv tx odd rule hz zx (tally_move w tj am_refl jd) zz power br
  have pz := op_hept_high w two hf dg hr rf rr hz zz power br hq low second
    scan rh fb rz
  have fy := op_quint_power w he ge hr re rr hq second scan pz
  have hy := op_period_power_count w hq.1 second
  obtain ⟨l,hl,yn⟩ := cd_mul w hy hn
  have al := op_reassociate w an' (aq_comm w yn (cd_axis w hn))
    (aq_comm w yx (cd_axis w (count_read_counts w read.2).1))
  have free := op_period_pair w hr (count_mul w hr.1 hr.1 rr)
    (aq_live w rr hr.2.1 hr.2.1) yn fy back
  refine op_hept_finish w two hf he oe dg ge hr rr hg rg eg hs se rs gg th hz
    (fun dz => odd (cd_trans w dz zx)) zz power br hl al free ?_
  intro diff
  have no := (multiplicity_power w hz zz F).2 diff
  have tn := (count_euclid w hf (op_period_power_count w hz.1 zz) hn an' tx).resolve_left
    (fun hit => (multiplicity_support w hf no).mp hit am_refl)
  exact ⟨cd_trans w tn ⟨y,hy,aq_comm w yn (cd_axis w hn)⟩,off tn⟩

#print axioms op_hept_exact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
