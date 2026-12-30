import OPNineFinish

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

variable {G : X → X → Prop} {L W : X}

/-- A prime missing every distance also misses the product.
    Keep the same exclusion on each pending row of the scan. -/
theorem op_cell_avoid (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (mm : am_mul Q e o m m L)
    (run : OPGridRun Q e o (OPGridDist Q e o m) L G W) (hp : CountPrime Q e o p)
    (avoid : ∀ i j v, Smaller Q e o i j → Smaller Q e o j L → OPGridDist Q e o m i j v →
      ¬ CountDvd Q e o p v) : ¬ CountDvd Q e o p W := by
  have hL := count_mul w hm hm mm
  obtain ⟨z,ll⟩ := (an_group w).reversible.toProbeSum.total L L
  have self : ∀ i, Within Q e o i i :=
    fun _ => ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩
  have unit : ¬ CountDvd Q e o p e := by
    rintro ⟨a,ha,pa⟩
    exact hp.2.2.1 (factor_one w hp.1 ha pa).1
  have keep : ∀ a b c, rc_count Q e o a → rc_count Q e o b → am_mul Q e o a b c →
      (¬ CountDvd Q e o p a) → (¬ CountDvd Q e o p b) → ¬ CountDvd Q e o p c :=
    fun _ _ _ ha hb ab ma mb hit => (count_euclid w hp ha hb ab hit).elim ma mb
  suffices rc_count Q e o L ∧ rc_count Q e o W ∧ (¬ CountDvd Q e o p W) ∧
      ∀ j a, rc_count Q e o j → Within Q e o L j → Smaller Q e o j L → G j a →
        rc_count Q e o a ∧ ¬ CountDvd Q e o p a from this.2.2.1
  refine run (fun i H s => Within Q e o i L →
    rc_count Q e o i ∧ rc_count Q e o s ∧ (¬ CountDvd Q e o p s) ∧
      ∀ j a, rc_count Q e o j → Within Q e o i j → Smaller Q e o j L → H j a →
        rc_count Q e o a ∧ ¬ CountDvd Q e o p a) ?_ ?_ (self L)
  · intro i io _
    exact ⟨rc_null io,count_one w,unit,fun _ _ _ _ _ ae =>
      ⟨count_move w (count_one w) (am_rev ae),fun pa => unit (cd_move w pa am_refl ae)⟩⟩
  intro i H s j a b t prev ij hit aa sb jl
  have weak : Within Q e o i j := ⟨e,count_one w,ij⟩
  obtain ⟨hi,hs,ms,old⟩ := prev (within_trans w weak jl)
  obtain ⟨ha,ma⟩ := old i a hi (self i) (op_grid_lt w hi hL ij jl) hit
  have hb := count_mul w ha ha aa
  refine ⟨rc_succ hi ij,count_mul w hs hb sb,
    keep s b t hs hb sb ms (keep a a b ha ha aa ma ma),?_⟩
  rintro k v hk jk kl ⟨r,g,kr,dist,rg⟩
  obtain ⟨hr,mr⟩ := old k r hk (within_trans w weak jk) kl kr
  have ik := op_grid_lt w hi hk ij jk
  have hg := (op_grid_dist_bound w hm mm ll ik kl dist).1
  exact ⟨count_mul w hr hg rg,keep r g v hr hg rg mr (avoid i k g ik kl dist)⟩

theorem op_cell_miss (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (mm : am_mul Q e o m m L) (ll : IntrinsicSum Q L L z)
    (run : OPGridRun Q e o (OPGridDist Q e o m) L G W)
    (hp : CountPrime Q e o p) (zp : Smaller Q e o z p) : ¬ CountDvd Q e o p W := by
  apply op_cell_avoid w hm mm run hp
  intro i j v ij jl dist pv
  obtain ⟨_,nv,vz⟩ := op_grid_dist_bound w hm mm ll ij jl dist
  exact read_no_back w zp (within_trans w (divisor_within w hp.1 nv pv) vz)

#print axioms op_cell_avoid
#print axioms op_cell_miss
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
