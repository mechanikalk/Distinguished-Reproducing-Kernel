import ParticleRotationReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b i j k r t Z : X}
variable {F' G' H' R' S' : X → X → Prop}

/-- On an exact graph the critical gap cancels its mixed coefficient.
    The two orders of applying the cycle and the area map therefore
    differ by the original input at every point. -/
theorem particle_covariance_shift (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (fs : MotionGain Q e o S' F' b) (gs : MotionGain Q e o S' G' a)
    (phaseGap : IntrinsicSum Q b Z a) (kr : TableAction K R')
    (ph : PowerSpace Q e o K r H')
    (fit : PlaneFit Q e o H' (BlockTwo Q e o f) i j k o)
    (ri : Aligned Q e i) (rk : Aligned Q e k) (jz : am_mul Q e o j Z e) :
    ∀ x y u v p, S' x y → AreaOutput Q e o f H' x u → AreaOutput Q e o f H' y v →
      R' u p → IntrinsicSum Q v x p := by
  have zj := am_reverse w jz
  have rz := ad_axis w zj
  obtain ⟨I,zi,_⟩ := am_total w rz i
  obtain ⟨N,zk,_⟩ := am_total w rz k
  have normalized : PlaneFit Q e o (SectionScale Q e o Z H') (BlockTwo Q e o f) I e N o := by
    intro x A B C D block
    obtain ⟨d,xd,read⟩ := fit x A B C D block
    obtain ⟨l,zd,_⟩ := am_total w rz d
    exact ⟨l,⟨d,xd,zd⟩,particle_blend_scale w read zi zj zk (am_zero_right w rz) zd⟩
  have power := (particle_power_space w kc lp r).2.1.1 Z H' rz ph
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨_,ii⟩ := add I I
  obtain ⟨_,nn⟩ := add N N
  intro x y u v p xy xu yv up
  obtain ⟨U,zu,_⟩ := am_total w rz u
  obtain ⟨V,zv,_⟩ := am_total w rz v
  obtain ⟨q,zx,_⟩ := am_total w rz x
  obtain ⟨d,ud⟩ := kr.total U
  have zp := (hs_action_linear w kc lp kr).2.2.2 up ud zu
  have scaled := particle_closure_shift w kc two three first second fr gr fs gs phaseGap
    power (am_closed w zi ri) (am_closed w zk rk) normalized ii nn x y U V d q xy
    (particle_closure_scale w xu zu) (particle_closure_scale w yv zv) ud zx
  exact ag_distrib w scaled (particle_reassociate w jz zv am_one_left)
    (particle_reassociate w jz zx am_one_left) (particle_reassociate w jz zp am_one_left)

#print axioms particle_covariance_shift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
