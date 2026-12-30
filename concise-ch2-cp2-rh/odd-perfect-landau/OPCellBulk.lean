import OPCellPriorBatch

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

variable {G : X → X → Prop} {F L W : X}

/-- A prime power missing from the grid forces a factor hit at or above m. -/
theorem op_cell_bulk_hit (w : rw_marked Q e o f M D P)
    (hf : rc_count Q e o F) (nf : ¬ SameRow Q F o)
    (hm : rc_count Q e o m) (mm : am_mul Q e o m m L)
    (run : OPGridRun Q e o (OPGridDist Q e o m) L G W)
    (prod : OPBatch Q e o F o k u) (hr : CountPrime Q e o r)
    (ri : rpow_at Q e o r i q) (qu : CountDvd Q e o q u) (miss : ¬ CountDvd Q e o q W) :
    ∃ j x a n, OPResidueBand Q e o k j ∧ am_mul Q e o F j x ∧ Within Q e o m x ∧
      am_mul Q e o x x a ∧ IntrinsicSum Q a e n ∧ CountDvd Q e o r n := by
  refine op_batch_induct prod (fun k u => CountDvd Q e o q u →
    ∃ j x a n, OPResidueBand Q e o k j ∧ am_mul Q e o F j x ∧ Within Q e o m x ∧
      am_mul Q e o x x a ∧ IntrinsicSum Q a e n ∧ CountDvd Q e o r n) ?_ ?_ qu
  · intro k u _ ue hit
    have hW := (op_cell_prior_cache w hm run).2.1
    exact (miss (cd_trans w hit ⟨W,hW,am_move w am_one_left (am_rev ue) am_refl am_refl⟩)).elim
  intro i j b x a n v y old ih ij fj ob xx ae nv qy
  obtain ⟨hi,hv,_⟩ := op_batch_live w hf (rc_null am_refl) old
  have fx := am_move w fj am_refl am_refl ((rc_add_zero w am_refl).mp (an_swap w ob))
  have hj := rc_succ hi ij
  have hx := count_mul w hf hj fx
  rcases op_bound w hm hx with mx|xm
  · have hn := rc_succ (count_mul w hx hx xx) ae
    rcases cd_decide w hr.1 hn with hit|absent
    · exact ⟨j,x,a,n,⟨hj,roc_live w hi ij,o,rc_null am_refl,
        (rc_add_zero w am_refl).mpr am_refl⟩,fx,mx,xx,ae,hit⟩
    obtain ⟨l,s,c,t,band,rest⟩ := ih (op_power_cancel w hr ri hn hv absent nv qy)
    exact ⟨l,s,c,t,((op_band_remove w ij).mp band).1,rest⟩
  exact (miss (cd_trans w qy (op_cell_batch w hf nf hm mm run
    (op_batch_step old ij fj ob xx ae nv) fx xm))).elim

/-- Above the prefix, a single return power covers the full scan
    multiplicity of each of its primes when the size test holds. -/
theorem op_cell_bulk (w : rw_marked Q e o f M D P)
    (hf : rc_count Q e o F) (nf : ¬ SameRow Q F o)
    (hm : rc_count Q e o m) (mm : am_mul Q e o m m L)
    (run : OPGridRun Q e o (OPGridDist Q e o m) L G W)
    (prod : OPBatch Q e o F o k u) (hz : rc_count Q e o z)
    (bound : ∀ j x a n r v, OPResidueBand Q e o k j → am_mul Q e o F j x →
      Within Q e o m x → am_mul Q e o x x a → IntrinsicSum Q a e n →
      CountPrime Q e o r → CountDvd Q e o r n → rpow_at Q e o r z v → Within Q e o u v)
    (hr : CountPrime Q e o r) (part : ¬ OPPrimePart Q e o r u W) :
    ∃ j x a n y, OPResidueBand Q e o k j ∧ am_mul Q e o F j x ∧
      Within Q e o m x ∧ am_mul Q e o x x a ∧ IntrinsicSum Q a e n ∧
      CountDvd Q e o r n ∧ rpow_at Q e o n z y ∧
      ¬ CountDvd Q e o y W := by
  obtain ⟨_,hu,nu⟩ := op_batch_live w hf (rc_null am_refl) prod
  obtain ⟨i,ti⟩ := tally_exists w (hit_weight w r) hu nu
  obtain ⟨q,ri,qu⟩ := (multiplicity_greatest w hr ti).1
  have hq := op_period_power_count w hr.1 ri
  have miss : ¬ CountDvd Q e o q W := by
    intro qw
    apply part
    intro b c rb cu
    have tq := (multiplicity_power w hr ri r).1 am_refl
    exact cd_trans w ((multiplicity_power_test w hr tq rb).mpr
      ((multiplicity_power_test w hr ti rb).mp cu)) qw
  obtain ⟨j,x,a,n,band,fj,mx,xx,ae,rn⟩ := op_cell_bulk_hit w hf nf hm mm run prod hr ri qu miss
  have hx := count_mul w hf band.1 fj
  have hn := rc_succ (count_mul w hx hx xx) ae
  obtain ⟨v,_,rz,_⟩ := rpow_total w (cd_axis w hr.1) hz
  obtain ⟨y,_,ny,_⟩ := rpow_total w (cd_axis w hn) hz
  have uv := bound j x a n r v band fj mx xx ae hr rn rz
  have qv := within_trans w (divisor_within w hq nu qu) uv
  exact ⟨j,x,a,n,y,band,fj,mx,xx,ae,rn,ny,fun yw =>
    miss (cd_trans w (op_scan_power w hr rn ny rz ri qv) yw)⟩

#print axioms op_cell_bulk_hit
#print axioms op_cell_bulk
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
