import OPRaiseHigh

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


/-- For B=2F³ and Z=2JFh the comparison J ≤ F gives
    FZ ≤ Bh ≤ q² ≤ q^J < Fr. Thus both E and Z lie below r.
    Their common residue would make the odd length E even. -/
theorem op_raise_miss {F J E B V U Z : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hf : CountPrime Q e o F)
    (hr : CountPrime Q e o r) (hq : CountPrime Q e o q)
    (ff : am_mul Q e o F F a) (af : am_mul Q e o a F b) (bb : IntrinsicSum Q b b B)
    (bq : Within Q e o B q) (je : IntrinsicSum Q J e E) (dj : Within Q e o d J)
    (ef : Within Q e o E F) (oe : ¬ CountDvd Q e o d E) (er : Smaller Q e o E r)
    (full : rpow_at Q e o q J y) (scan : DivisorRead Q e o y i z)
    (fr : am_mul Q e o F r z) (hh : rc_count Q e o h) (he : IntrinsicSum Q h e q)
    (fh : am_mul Q e o F h V) (jv : am_mul Q e o J V U)
    (uu : IntrinsicSum Q U U Z) (eq : CongruentCount Q e o r E Z) : False := by
  have one := count_one w
  have hd := rc_succ one two
  have hj := rpow_count full
  have ha := count_mul w hf.1 hf.1 ff
  have hb := count_mul w ha hf.1 af
  have hv := count_mul w hf.1 hh fh
  have hu := count_mul w hj hv jv
  have hz := count_add w hu hu uu
  have jf := within_trans w ⟨e,one,je⟩ ef
  obtain ⟨s,hs,fv⟩ := cd_mul w hf.1 hv
  have us := op_within_mul w hv jf (aq_comm w jv (cd_axis w hv)) (aq_comm w fv (cd_axis w hv))
  have ah := am_compose w ff fh fv
  obtain ⟨k,_,fs⟩ := cd_mul w hf.1 hs
  have bh := am_compose w (aq_comm w af (cd_axis w hf.1)) ah fs
  obtain ⟨l,_,bh'⟩ := cd_mul w (count_add w hb hb bb) hh
  have kk := ad_right w (an_group w) bb bh bh bh'
  obtain ⟨t,_,fu⟩ := cd_mul w hf.1 hu
  obtain ⟨m,_,fz⟩ := cd_mul w hf.1 hz
  have tt := ag_distrib w uu fu fu fz
  have ml := op_within_mul w hd (op_within_mul w hf.1 us fu fs)
    ((ri_double w two).mpr tt) ((ri_double w two).mpr kk)
  obtain ⟨n,_,qq⟩ := cd_mul w hq.1 hq.1
  have ln := op_mul_limits w hq.1 hh bq ⟨e,one,he⟩ bh' qq
  have ny := op_cap_envelope_exp w hq.1 hq.2.1
    (rpow_succ (rpow_one w (cd_axis w hq.1)) two qq) full dj
  have nj : ¬ SameRow Q J o := by
    obtain ⟨c,hc,dc⟩ := dj
    exact fun jo => roc_live w one two (ro_proper w (roc_nonnegative w hd)
      (roc_nonnegative w hc) ((ag_rows w am_refl am_refl jo).mp dc)).1
  have yz := (op_repeated_scan w hq full scan).1 nj
  have zr := (op_bound w hr.1 hz).resolve_left fun rz =>
    read_no_back w yz (within_trans w (op_within_mul w hf.1 rz fr fz)
      (within_trans w ml (within_trans w ln ny)))
  have ez := residue_small_eq w hr.1 (rc_succ hj je) hz er zr eq
  exact oe ⟨U,hu,am_move w ((ri_double w two).mpr uu) am_refl am_refl (am_rev ez)⟩

#print axioms op_raise_miss
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
