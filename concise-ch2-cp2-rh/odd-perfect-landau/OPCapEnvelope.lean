import OPCapEnvelopePair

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

/-- For fixed v and T choose the bound before any prime, exponent
    or contributing power. Put E=T+1, K=v(v+2(2v)^T), U=K^E.
    The chosen count is the E-th power of the square of v(U+1). -/
theorem op_cap_envelope {T : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hv : rc_count Q e o v)
    (nv : ¬ SameRow Q v o) (hT : rc_count Q e o T) :
    ∃ Z, rc_count Q e o Z ∧
      ∀ p k L A u x X' q h g G H H' C D' P' J S,
        CountPrime Q e o p → rpow_at Q e o p k A → IntrinsicSum Q k e L →
        Within Q e o u T → rc_count Q e o u → rc_count Q e o x →
        (∃ E R, IntrinsicSum Q T e E ∧ am_mul Q e o E x R ∧ Within Q e o L R) →
        rpow_at Q e o p x X' → rc_count Q e o q → rc_count Q e o h →
        IntrinsicSum Q h e q → rc_count Q e o g → Within Q e o g v →
        am_mul Q e o g h G → rpow_at Q e o G u H → am_mul Q e o H G H' →
        rc_count Q e o C → rc_count Q e o D' → am_mul Q e o C D' X' →
        rpow_at Q e o g u P' → rpow_at Q e o d u J → am_mul Q e o P' J S →
        (Within Q e o q v ∨ ∃ s, IntrinsicSum Q S S s ∧ Within Q e o q s) →
        (∃ i j, IntrinsicSum Q H e i ∧ am_mul Q e o v i j ∧ Within Q e o D' j) →
        (∃ i j, IntrinsicSum Q H' e i ∧ am_mul Q e o v i j ∧ Within Q e o C j) →
        Within Q e o A Z := by
  obtain ⟨E,te⟩ := (an_group w).reversible.toProbeSum.total T e
  obtain ⟨K,hK,nK,base⟩ := op_cap_envelope_base w two hv nv hT
  obtain ⟨Y,hY,pair⟩ := op_cap_envelope_pair w hv hK nK hT te
  obtain ⟨Z,_,yz,_⟩ := rpow_total w (cd_axis w hY) (rc_succ hT te)
  refine ⟨Z,op_period_power_count w hY yz,?_⟩
  intro p k L A u x X' q h g G H H' C D' P' J S hp pk kl ut hu hx length px
    _ hh he hg gv gh gu hG _ hd cd gp dj pj alt db cb
  have gk := base u q h g G P' J S ut hh he hg gv gh gp dj pj alt
  have xy := pair u G H H' C D' X' ut hu (count_mul w hg hh gh) gk gu hG hd cd db cb
  exact op_cap_envelope_raise w te yz hp pk kl hx length px xy

#print axioms op_cap_envelope
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
