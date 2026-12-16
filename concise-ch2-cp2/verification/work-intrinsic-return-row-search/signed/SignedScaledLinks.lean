import SignedScaledDual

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

/-- The loop test selects which zero output detects the incoming
    contact. Every returned name of that output has the same test. -/
theorem hs_scaled_zero (w : rw_marked Q e o f M D P)
    (p : rpb_test Q o Z) (move : ∀ {x u y v t}, am_mul Q e o r x u → Z x y v t → rmv Q e o u y v t)
    (h : hs_channel Q e o Z K) (rx : am_mul Q e o r x u) :
    (K x y o ↔ Q u y) ∧ ∀ z, K x y z → (SameRow Q z o ↔ Q u y) := by
  rcases hs_channel_output w p move h rx with ⟨off,k⟩|⟨on,l⟩
  · exact ⟨(k y o).trans (((ac_vanish w).2 off).1 u y),
      fun z v => (ac_compact_zero w ((k y z).mp v)).2 off⟩
  exact ⟨(l y o).trans (((ac_vanish w).1 on).1 u y),
    fun z v => (ac_partner_zero w ((l y z).mp v)).1 on⟩

/-- A constant row occurs exactly when its scaled index vanishes.
    Testing at the blank column rules out a constant zero output. -/
theorem hs_scaled_constant (w : rw_marked Q e o f M D P)
    (p : rpb_test Q o Z) (move : ∀ {x u y v t}, am_mul Q e o r x u → Z x y v t → rmv Q e o u y v t)
    (h : hs_channel Q e o Z K) (rx : am_mul Q e o r x u) :
    ((∃ i, ConstantRow K x i) → SameRow Q u o) ∧
    (SameRow Q u o → ConstantRow K x e) := by
  constructor
  · rintro ⟨i,c⟩
    have nz : ¬ SameRow Q i o := fun io =>
      ra_origin w u (w.1 _ _ (((hs_scaled_zero w p move h rx).2 i (c o)).mp io))
    apply (am_is_zero w).mp
    intro y uy
    exact nz (((hs_scaled_zero w p move h rx).2 i (c y)).mpr uy)
  intro uo y
  have ro := am_move w rx am_refl am_refl uo
  rcases hs_channel_output w p move h ro with ⟨_,k⟩|⟨_,l⟩
  · exact (k y e).mpr (ac_unit w (ap_zero w y)).1
  exact (l y e).mpr (ac_unit w (ap_zero w y)).2

theorem hs_scaled_edge (w : rw_marked Q e o f M D P)
    (p : rpb_test Q o Z) (move : ∀ {x u y v t}, am_mul Q e o r x u → Z x y v t → rmv Q e o u y v t)
    (h : hs_channel Q e o Z K) (rx : am_mul Q e o r x u) :
    KernelEdges K x y ↔ SameRow Q r o ∨ Q u y := by
  constructor
  · rintro ⟨z,i,xy,c⟩
    obtain ⟨t,rz,_⟩ := am_total w (ad_axis w rx) z
    have to' := (hs_scaled_constant w p move h rz).1 ⟨i,c⟩
    exact ((am_zero w rz).mp to').imp id ((hs_scaled_zero w p move h rx).2 z xy).mp
  rintro (ro|uy)
  · have zero (t : X) : ConstantRow K t e :=
      (hs_scaled_constant w p move h (x := t) (u := o) (.inl ⟨ro,am_refl⟩)).2 am_refl
    exact ⟨e,e,zero x y,zero e⟩
  exact ⟨o,e,(hs_scaled_zero w p move h rx).1.mpr uy,
    (hs_scaled_constant w p move h (am_zero_right w (ad_axis w rx))).2 am_refl⟩

/-- Exact description of the decoded incidence before calibration.
    The alternate order of the two table indices gives the same test
    because the coefficient is self-adjoint. -/
theorem hs_scaled_links (w : rw_marked Q e o f M D P)
    (p : rpb_test Q o Z) (move : ∀ {x u y v t}, am_mul Q e o r x u → Z x y v t → rmv Q e o u y v t)
    (h : hs_channel Q e o Z K) (rr : am_star Q e o r r) (rx : am_mul Q e o r x u) :
    Links K x y ↔ SameRow Q r o ∨ Q u y := by
  constructor
  · rintro (xy|yx)
    · exact (hs_scaled_edge w p move h rx).mp xy
    obtain ⟨v,ry,_⟩ := am_total w (ad_axis w rx) y
    have swap : Q v x → Q u y := fun vx => (am_adjoint w rr rx ry).mpr (w.1 _ _ vx)
    exact ((hs_scaled_edge w p move h ry).mp yx).imp id swap
  exact fun s => .inl ((hs_scaled_edge w p move h rx).mpr s)

/-- Testing one incident pair at the unit and one missing origin
    contact suffices to fix the coefficient. -/
theorem hs_two_contacts (w : rw_marked Q e o f M D P)
    (p : rpb_test Q o Z) (move : ∀ {x u y v t}, am_mul Q e o r x u → Z x y v t → rmv Q e o u y v t)
    (h : hs_channel Q e o Z K) (rr : am_star Q e o r r)
    (ek : Q e k) (keep : Links K e k) (blank : ¬ Links K o e) : SameRow Q r e := by
  have ra := am_star_axis w rr
  have nz : ¬ SameRow Q r o := fun ro =>
    blank ((hs_scaled_links w p move h rr (am_zero_right w ra)).mpr (.inl ro))
  have rk := ((hs_scaled_links w p move h rr (am_one_right w ra)).mp keep).resolve_left nz
  exact (ac_level w ra am_unit ek).mpr rk

theorem hs_scale_exact (w : rw_marked Q e o f M D P)
    (p : rpb_test Q o Z) (move : ∀ {x u y v t}, am_mul Q e o r x u → Z x y v t → rmv Q e o u y v t)
    (h : hs_channel Q e o Z K) (rr : am_star Q e o r r) :
    Equivalent Q (Links K) ↔ SameRow Q r e := by
  constructor
  · intro d
    obtain ⟨k,ke⟩ := (pmx_contact w.1 (ra_step w) w.2.2.2.1).1
    have ek := w.1 _ _ ke
    exact hs_two_contacts w p move h rr ek ((d e k).mp ek)
      (fun hit => ra_origin w e ((d o e).mpr hit))
  intro re x y
  have rx : am_mul Q e o r x x := am_move w am_one_left (am_rev re) am_refl am_refl
  have nz : ¬ SameRow Q r o := fun ro => am_one_live w (am_trans (am_rev re) ro)
  exact Iff.trans ⟨Or.inr,fun a => a.resolve_left nz⟩ (hs_scaled_links w p move h rr rx).symm

#print axioms hs_scaled_zero
#print axioms hs_scaled_constant
#print axioms hs_scaled_edge
#print axioms hs_scaled_links
#print axioms hs_two_contacts
#print axioms hs_scale_exact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
