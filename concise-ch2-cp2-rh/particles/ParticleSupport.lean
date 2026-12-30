import ParticleCensus
import ThermalDifference

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {e o f a b j k l n z : X}

/-- Equal label rows give equal successor squares. The two successors
    are positive, so only the equal-row alternative survives. -/
theorem particle_label_rows (w : rw_marked Q e o f M D₀ P)
    (hj : rc_count Q e o j) (hn : rc_count Q e o n)
    (first : ZLabel Q e o j l) (second : ZLabel Q e o n z) :
    SameRow Q l z ↔ SameRow Q j n := by
  have g := an_group w
  have add := g.reversible.toProbeSum.total
  obtain ⟨u,ju⟩ := add j e
  obtain ⟨v,nv⟩ := add n e
  obtain ⟨x,lx⟩ := add l e
  constructor
  · intro lz
    have zx := (ag_rows w lz am_refl am_refl).mp lx
    have uv := (rr_square_split w (zlabel_square w first ju lx)
      (zlabel_square w second nv zx)).resolve_right
      (fun h => roc_live w hj ju (ro_proper w (roc_nonnegative w (rc_succ hj ju))
        (roc_nonnegative w (rc_succ hn nv)) h).1)
    exact rc_injective w ju nv uv
  intro jn
  obtain ⟨y,zy⟩ := add z e
  have uv := g.single ((ag_rows w jn am_refl am_refl).mp ju) nv
  have xy := am_congr w (zlabel_square w first ju lx) (zlabel_square w second nv zy) uv uv
  exact rc_injective w lx zy xy

/-- A step preserves a nonblank coefficient exactly until the
    current count meets the count of the response label. -/
theorem particle_step_support (w : rw_marked Q e o f M D₀ P)
    (hj : rc_count Q e o j) (hn : rc_count Q e o n)
    (label : ZLabel Q e o n l) (step : ZStep Q e o l j k a b) :
    ¬ SameRow Q b o ↔ ¬ SameRow Q a o ∧ ¬ SameRow Q j n := by
  obtain ⟨r,t,q,u,v,jk,kr,jr,lq,qa,prod,vb⟩ := step
  have atj : ZLabel Q e o j t := ⟨k,r,jk,kr,jr⟩
  have same := particle_label_rows w hj hn atj label
  have nv := aq_live w prod (roc_live w hj jk) (roc_live w (rc_succ hj jk) kr)
  have zero : SameRow Q q o ↔ SameRow Q j n := by
    constructor
    · exact fun qo => same.mp (am_rev ((rc_add_zero w qo).mp lq))
    intro jn
    exact (an_group w).cancel lq ((rc_add_zero w am_refl).mpr (am_rev (same.mpr jn))) am_refl
  constructor
  · intro nb
    have nu : ¬ SameRow Q u o := fun uo => nb (((am_zero w vb).mp uo).resolve_left nv)
    exact ⟨fun ao => nu ((am_zero w qa).mpr (.inr ao)),
      fun jn => nu ((am_zero w qa).mpr (.inl (zero.mpr jn)))⟩
  rintro ⟨na,ne⟩ bo
  exact ne (zero.mp (((am_zero w qa).mp ((am_zero w vb).mpr (.inr bo))).resolve_right na))

/-- Moving to the next count in the measured projection range
    excludes precisely the shell's endpoint row. -/
theorem particle_projection_succ (w : rw_marked Q e o f M D₀ P)
    (hj : rc_count Q e o j) (hn : rc_count Q e o n) (jk : IntrinsicSum Q j e k) :
    ShellProjection Q e o n k ↔ ShellProjection Q e o n j ∧ ¬ SameRow Q j n := by
  obtain ⟨h,en⟩ := (an_group w).reversible.toProbeSum.total e n
  have current := thermal_projection_count w hn hj en
  have present := current.1.trans current.2
  have next := (thermal_projection_count w hn (rc_succ hj jk) en).1.trans
    (thermal_translate w (an_swap w jk) en).symm
  constructor
  · intro obs
    obtain ⟨d,hd,nd,jd⟩ := (roc_gap w hj hn).mp (next.mp obs)
    exact ⟨present.mpr ⟨d,hd,jd⟩,fun jn =>
      nd ((an_group w).cancel jd ((rc_add_zero w am_refl).mpr jn) am_refl)⟩
  rintro ⟨obs,ne⟩
  obtain ⟨d,hd,jd⟩ := present.mp obs
  exact next.mpr ((roc_gap w hj hn).mpr ⟨d,hd,fun dz => ne ((rc_add_zero w dz).mp jd),jd⟩)

/-- The support of the normalized coefficient path is exactly the
    measured shell projection range on its count rows. -/
theorem particle_support (w : rw_marked Q e o f M D₀ P) (hn : rc_count Q e o n)
    (label : ZLabel Q e o n l) (path : ZCoeff Q e o l j a) :
    ¬ SameRow Q a o ↔ ShellProjection Q e o n j := by
  refine path (fun j a => ¬ SameRow Q a o ↔ ShellProjection Q e o n j) ?_ ?_
  · have zn := ((an_group w).reversible.toProbeSum.zero (ra_origin w) n).1
    exact ⟨fun _ => (thermal_projection_iff w).mpr
      ⟨roc_nonnegative w (rc_null am_refl),n,roc_nonnegative w hn,zn⟩,
      fun _ => am_one_live w⟩
  intro i k x y hi _ ih step
  have live := particle_step_support w hi hn label step
  have obs := particle_projection_succ w hi hn (zstep_succ step)
  constructor
  · intro ny
    obtain ⟨nx,ne⟩ := live.mp ny
    exact obs.mpr ⟨ih.mp nx,ne⟩
  intro seen
  obtain ⟨prev,ne⟩ := obs.mp seen
  exact live.mpr ⟨ih.mpr prev,ne⟩

#print axioms particle_label_rows
#print axioms particle_step_support
#print axioms particle_projection_succ
#print axioms particle_support
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
