import OPFiveSixth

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

/-- A prime shared by the norms of complementary inputs
    but absent from their sum identifies their residues. -/
theorem op_trio_extra (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (hz : rc_count Q e o z) (zx : IntrinsicSum Q z x m)
    (hr : CountPrime Q e o r) (miss : ¬ CountDvd Q e o r m)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e b) (rb : CountDvd Q e o r b)
    (zz : am_mul Q e o z z k) (ke : IntrinsicSum Q k e l) (rl : CountDvd Q e o r l) :
    CongruentCount Q e o r x z := by
  have hm := count_add w hz hx zx
  obtain ⟨v,hv,gap⟩ := rc_distance w hx hz
  obtain ⟨u,hu,vm⟩ := cd_mul w hv hm
  have ru : CountDvd Q e o r u := by
    rcases gap with xv|zv
    · have au := op_gap_difference w hx hv hz xv zx xx vm zz
      exact cd_diff w hr.1 hu rb rl (bezout_translate w au (an_swap w ae) (an_swap w ke))
    have ku := op_gap_difference w hz hv hx zv (an_swap w zx) zz vm xx
    exact cd_diff w hr.1 hu rl rb (bezout_translate w ku (an_swap w ke) (an_swap w ae))
  obtain ⟨t,ht,rt⟩ := (count_euclid w hr hv hm vm ru).resolve_right miss
  rcases gap with xv|zv
  · exact residue_add_multiple w hx hr.1 hr.2.1 ht rt xv
  exact residue_symm (residue_add_multiple w hz hr.1 hr.2.1 ht rt zv)

/-- Let two roots below hc agree modulo h. A further prime
    shared by both norms and the reflected larger root's norm
    must divide one of two positive multiples of h below hc.
    If absent from hc, this prime is strictly below c. -/
theorem op_trio_small (w : rw_marked Q e o f M D P)
    (hh : rc_count Q e o h) (hc : rc_count Q e o c)
    (hy : rc_count Q e o y) (hz : rc_count Q e o z) (nz : ¬ SameRow Q z o)
    (hcM : am_mul Q e o h c m) (zx : IntrinsicSum Q z x m)
    (hg : rc_count Q e o g) (ng : ¬ SameRow Q g o) (yg : IntrinsicSum Q y g x)
    (hgap : CountDvd Q e o h g) (hr : CountPrime Q e o r) (miss : ¬ CountDvd Q e o r m)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e b) (rb : CountDvd Q e o r b)
    (yy : am_mul Q e o y y i) (ie : IntrinsicSum Q i e j) (rj : CountDvd Q e o r j)
    (zz : am_mul Q e o z z k) (ke : IntrinsicSum Q k e l) (rl : CountDvd Q e o r l) :
    Smaller Q e o r c := by
  have hx := count_add w hy hg yg
  have free : ¬ CountDvd Q e o r h := fun rh => miss (cd_trans w rh ⟨c,hc,hcM⟩)
  have shrink : ∀ d, (¬ SameRow Q d o) → Smaller Q e o d m →
      CountDvd Q e o h d → CountDvd Q e o r d → Smaller Q e o r c := by
    rintro d nd dm ⟨v,hv,hv'⟩ rd
    have nv : ¬ SameRow Q v o := fun vo => nd ((am_zero w hv').mpr (.inr vo))
    have rv := (count_euclid w hr hh hv hv' rd).resolve_left free
    exact (op_bound w hc hr.1).resolve_left fun cr => read_no_back w dm
      (op_within_mul w hh (within_trans w cr (divisor_within w hr.1 nv rv)) hcM hv')
  obtain ⟨t,yz⟩ := (an_group w).reversible.toProbeSum.total y z
  have ht := count_add w hy hz yz
  have nt : ¬ SameRow Q t o := fun to' => nz (ro_proper w (roc_nonnegative w hy)
    (roc_nonnegative w hz) ((ag_rows w am_refl am_refl to').mp yz)).2
  have gt := az_rotate w (an_swap w yg) yz (an_swap w zx)
  obtain ⟨s,xy⟩ := (an_group w).reversible.toProbeSum.total x y
  have hs := count_add w hx hy xy
  obtain ⟨u,hu,gs⟩ := cd_mul w hg hs
  have iu := op_gap_difference w hy hg hx yg xy yy gs xx
  have ru := cd_diff w hr.1 hu rj rb (bezout_translate w iu (an_swap w ie) (an_swap w ae))
  rcases count_euclid w hr hg hs gs ru with rg|rs
  · exact shrink g ng ⟨t,ht,nt,gt⟩ hgap rg
  have xz := op_trio_extra w hx hz zx hr miss xx ae rb zz ke rl
  have rt := residue_dvd_transport w hr.1 (residue_add_right w hr.1 hr.2.1 xz hy xy
    (an_swap w yz)) rs
  exact shrink t nt ⟨g,hg,ng,an_swap w gt⟩ (cd_diff w hh ht hgap ⟨c,hc,hcM⟩ gt) rt

#print axioms op_trio_extra
#print axioms op_trio_small
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
