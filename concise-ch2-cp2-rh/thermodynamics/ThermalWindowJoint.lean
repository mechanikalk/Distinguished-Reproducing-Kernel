import ThermalWindowBox

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

variable {u₁ u₂ : X}

/-- At any grid reaching the four quadrances and the unit,
    the four spread windows measure a common denominator for
    the normalized product and the product of calibrated totals. -/
theorem thermal_window_joint (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (five : IntrinsicSum Q r s k) (six : am_mul Q e o s r i)
    (cm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (mh : IntrinsicSum Q m e h) (hh : IntrinsicSum Q h h n)
    (tm : am_mul Q e o n T m) (se : am_mul Q e o n S e)
    (pair : CoupledModes Q e o K L r s m p T S F G j l A N U V)
    (first : ModeReading Q e o K L n m A₁ B₁ Z₁)
    (last : ModeReading Q e o K L n e A₂ B₂ Z₂) (prod : am_mul Q e o Z₁ Z₂ Z)
    (tt : IntrinsicSum Q T T q) (ss : IntrinsicSum Q S S t)
    (p₁ : ro_positive Q e o u₁) (p₂ : ro_positive Q e o u₂)
    (sq : am_mul Q e o s u₁ q) (ra : am_mul Q e o r u₁ a) (aq : IntrinsicSum Q a u₁ q)
    (st : am_mul Q e o s u₂ t) (rb : am_mul Q e o r u₂ b) (bt : IntrinsicSum Q b u₂ t)
    (vu : IntrinsicSum Q v u e) (pu : ro_positive Q e o u) (endpt : SpanReach Q e o v e)
    (rq : SpanReach Q e o v q) (rc : SpanReach Q e o v a)
    (rt : SpanReach Q e o v t) (re : SpanReach Q e o v b) :
    ∃ L₁ L₂ X₁ X₂ D W J, IntrinsicSum Q q L₁ e ∧ IntrinsicSum Q a L₂ e ∧
      IntrinsicSum Q t X₁ e ∧ IntrinsicSum Q b X₂ e ∧
      SpanReach Q e o v u₁ ∧ SpanReach Q e o v u₂ ∧
      SpanReach Q e o v L₁ ∧ SpanReach Q e o v L₂ ∧ SpanReach Q e o v X₁ ∧ SpanReach Q e o v X₂ ∧
      WindowBox Q e o v u L₁ L₂ X₁ X₂ D ∧
      WindowBox Q e o v u e e e e W ∧ WindowBox Q e o v u u₁ u₁ u₂ u₂ J ∧
      rc_count Q e o D ∧ ro_positive Q e o D ∧ rc_count Q e o W ∧ rc_count Q e o J ∧
      am_mul Q e o D N W ∧ am_mul Q e o D Z J ∧
      ∀ N' Z', (∃ d' w' j', WindowBox Q e o v u L₁ L₂ X₁ X₂ d' ∧
        WindowBox Q e o v u e e e e w' ∧ WindowBox Q e o v u u₁ u₁ u₂ u₂ j' ∧
        am_mul Q e o d' N' w' ∧ am_mul Q e o d' Z' j') ↔ SameRow Q N' N ∧ SameRow Q Z' Z := by
  obtain ⟨_,g,cg,ug⟩ := (thermal_span_rank w vu pu).mp endpt
  have ch := rc_succ cm mh
  have cn := count_add w ch ch hh
  obtain ⟨_,mm⟩ := (an_group w).reversible.toProbeSum.total m m
  have mn := thermal_add_lt w (roc_next w mh) (roc_next w mh) mm hh
  have eh : ro_less Q e o e h := ⟨m,⟨roc_nonnegative w cm,nm⟩,an_swap w mh⟩
  have en := thermal_add_lt w eh eh two hh
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,outer,_,inner,_,_,_,_,_,_,rj,_⟩ := pair
  obtain ⟨L₁,L₂,_,_,_,ql,al,rl,rl',d₁,w₁,j₁,dr,dz⟩ :=
    thermal_window_fit w k' l' two three five six cn cm nm mm mn tm outer first
      vu pu cg ug tt rq rc p₁ sq ra aq
  obtain ⟨X₁,X₂,_,_,_,tx,bx,rx,rx',d₂,w₂,j₂,di,dy⟩ :=
    thermal_window_fit w k' l' two three five six cn (count_one w) (am_one_live w) two en se
      inner last vu pu cg ug ss rt re p₂ st rb bt
  obtain ⟨D,W,J,den,full,gap,dn,dz'⟩ :=
    thermal_window_join w d₁ w₁ j₁ dr dz d₂ w₂ j₂ di dy rj prod
  exact ⟨L₁,L₂,X₁,X₂,D,W,J,ql,al,tx,bx,
    thermal_span_gap w vu pu rc rq p₁ aq,thermal_span_gap w vu pu re rt p₂ bt,
    rl,rl',rx,rx',den,full,gap,den.1,den.2.1,full.1,gap.1,dn,dz',
    thermal_window_unique w den full gap dn dz'⟩

#print axioms thermal_window_joint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
