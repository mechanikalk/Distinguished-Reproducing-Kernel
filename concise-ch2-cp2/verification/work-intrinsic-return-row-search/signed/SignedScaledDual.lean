import SignedScaledMove

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}

variable {H J R N : X → X → Prop}
variable {Z : X → X → X → X → Prop}

/-- A cycle determines the opposite of the scaled point. Cancellation
    of the coefficient would lose the stationary case. -/
theorem hs_cycle_scaled (w : rw_marked Q e o f M D P)
    (move : ∀ {x u y v t}, am_mul Q e o r x u → Z x y v t → rmv Q e o u y v t)
    (rx : am_mul Q e o r x u) (rt : am_mul Q e o r t v)
    (c : rf_cycle Q Z x t) : IntrinsicSum Q u v o := by
  obtain ⟨k,i,a,b,ik,ak,ia,ab,bi⟩ := c
  exact (raq_back w ik ak (move rx ia) (move rt ab)).mp bi

theorem hs_scaled_opposite (w : rw_marked Q e o f M D P)
    (p : rpb_test Q o Z) (move : ∀ {x u y v t}, am_mul Q e o r x u → Z x y v t → rmv Q e o u y v t)
    (rx : am_mul Q e o r x u) (xt : IntrinsicSum Q x t o) :
    rf_inverse Q (rf_action Q Z t y) e z ↔ ac_partner Q e o u y z := by
  have ra := ad_axis w rx
  obtain ⟨v,rt,_⟩ := am_total w ra t
  have uv := ag_distrib w xt rx rt (am_zero_right w ra)
  obtain ⟨_,c,_⟩ := (ac_total w v y).1
  exact (hs_scaled_inverse w p move rt c).trans (ac_dual_iff w uv c).symm

theorem hs_scaled_partner (w : rw_marked Q e o f M D P)
    (p : rpb_test Q o Z) (move : ∀ {x u y v t}, am_mul Q e o r x u → Z x y v t → rmv Q e o u y v t)
    (rx : am_mul Q e o r x u) :
    rf_partner Q Z e x y z ↔ ac_partner Q e o u y z := by
  constructor
  · rintro ⟨t,cyc,h⟩
    obtain ⟨v,rt,_⟩ := am_total w (ad_axis w rx) t
    have uv := hs_cycle_scaled w move rx rt cyc
    obtain ⟨_,c,_⟩ := (ac_total w v y).1
    exact (ac_dual_iff w uv c).mpr ((hs_scaled_inverse w p move rt c).mp h)
  intro h
  obtain ⟨t,xt,_⟩ := (an_group w).inverse x
  exact ⟨t,rax_cycle w p xt,(hs_scaled_opposite w p move rx xt).mpr h⟩

/-- The reverse channel can use an additive opposite with no cycle
    predicate. This equivalence precedes the proof of unit scale. -/
theorem hs_opposite_read (w : rw_marked Q e o f M D P) (p : rpb_test Q o Z) :
    rf_partner Q Z e x y z ↔ ∃ t, IntrinsicSum Q x t o ∧ rf_inverse Q (rf_action Q Z t y) e z := by
  obtain ⟨_,rr,move⟩ := hs_response_scale w p
  obtain ⟨_,rx,_⟩ := am_total w (am_star_axis w rr) x
  constructor
  · intro h
    obtain ⟨t,xt,_⟩ := (an_group w).inverse x
    exact ⟨t,xt,(hs_scaled_opposite w p move rx xt).mpr ((hs_scaled_partner w p move rx).mp h)⟩
  rintro ⟨t,xt,h⟩
  exact ⟨t,rax_cycle w p xt,h⟩

/-- One readout, selected by contact at the unit. The opposite is
    computed by the intrinsic sum. There is no coefficient condition,
    cycle clause, other table, or prescribed power in this test. -/
def hs_channel (Q : X → X → Prop) (e o : X) (Z : X → X → X → X → Prop)
    (K : X → X → X → Prop) :=
  (¬ Q e e ∧ ∀ x y z, K x y z ↔ rf_value Q Z e x y z) ∨
  (Q e e ∧ ∀ x y z, K x y z ↔ ∃ t, IntrinsicSum Q x t o ∧ rf_inverse Q (rf_action Q Z t y) e z)

theorem hs_channel_raw (w : rw_marked Q e o f M D P) (p : rpb_test Q o Z) :
    hs_channel Q e o Z K ↔
      (¬ Q e e ∧ ∀ x y z, K x y z ↔ rf_value Q Z e x y z) ∨
      (Q e e ∧ ∀ x y z, K x y z ↔ rf_partner Q Z e x y z) := by
  constructor
  · rintro (k|⟨on,h⟩)
    · exact .inl k
    exact .inr ⟨on,fun x y z => (h x y z).trans (hs_opposite_read w p).symm⟩
  rintro (k|⟨on,h⟩)
  · exact .inl k
  exact .inr ⟨on,fun x y z => (h x y z).trans (hs_opposite_read w p)⟩

theorem hs_channel_output (w : rw_marked Q e o f M D P)
    (p : rpb_test Q o Z) (move : ∀ {x u y v t}, am_mul Q e o r x u → Z x y v t → rmv Q e o u y v t)
    (h : hs_channel Q e o Z K) (rx : am_mul Q e o r x u) :
    (¬ Q e e ∧ ∀ y z, K x y z ↔ ac_compact Q e o u y z) ∨
    (Q e e ∧ ∀ y z, K x y z ↔ ac_partner Q e o u y z) := by
  rcases (hs_channel_raw w p).mp h with ⟨off,k⟩|⟨on,l⟩
  · exact .inl ⟨off,fun y z => (k x y z).trans (hs_scaled_value w p move rx)⟩
  exact .inr ⟨on,fun y z => (l x y z).trans (hs_scaled_partner w p move rx)⟩

#print axioms hs_cycle_scaled
#print axioms hs_scaled_opposite
#print axioms hs_scaled_partner
#print axioms hs_opposite_read
#print axioms hs_channel
#print axioms hs_channel_raw
#print axioms hs_channel_output
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
