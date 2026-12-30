import BJScale

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}


variable {g h A B E F G H R S T U V W Y Z : X}
variable {C : X → X → X → X → X → X → X → X → X → X → Prop}

/-- Reverse the comparison. A second shift with the very same
    normalized area is either unchanged or paired to the first. -/
theorem bj_pair (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (seq : HVSequence Q e o i p C) (pn : NormAt Q e o p n)
    (rz : Aligned Q e z) (rr : Aligned Q e r) (nr : ¬ SameRow Q r o) (rs : Aligned Q e s)
    (val : HVAt Q C z z c t) (read : BJScale Q e o C z r d) :
    BJScale Q e o C z s d ↔ SameRow Q r s ∨ am_mul Q e o r s n := by
  have grp := an_group w
  obtain ⟨b,cd⟩ := grp.reversible.toProbeSum.total c d
  obtain ⟨u,ru⟩ := grp.reversible.onto r b
  have mul := (bj_factor w hi seq pn rz rr val cd ru).mp read
  constructor
  · intro other
    obtain ⟨v,sv⟩ := grp.reversible.onto s b
    have prod := (bj_factor w hi seq pn rz rs val cd sv).mp other
    obtain ⟨a,ra⟩ := grp.reversible.onto r s
    obtain ⟨_,av⟩ := grp.reversible.toProbeSum.total a v
    have eq := grp.cancel (az_rotate w ra av sv) ru am_refl
    rcases bp_pair w mul prod ra (an_swap w ((ag_rows w am_refl am_refl eq).mp av)) with h|h
    · exact .inl h
    exact .inr (am_move w mul am_refl h am_refl)
  rintro (same|prod)
  · exact (bj_factor w hi seq pn rz rs val cd ((ag_rows w same am_refl am_refl).mp ru)).mpr
      (am_move w mul same am_refl am_refl)
  have eq := am_cancel w nr mul prod
  exact (bj_factor w hi seq pn rz rs val cd
    (an_swap w ((ag_rows w am_refl (eq.mpr am_refl) am_refl).mp ru))).mpr (aq_comm w prod rs)

/-- Test both proposed products on the same columns. Two distinct
    shifts with product n² cannot give a common reading when n = 2. -/
def BJMirror (Q : X → X → Prop) (e o n j : X)
    (C : X → X → X → X → X → X → X → X → X → X → Prop) : Prop :=
  ∀ z, Aligned Q e z →
    (∃ d, BJScale Q e o C z e d ∧ BJScale Q e o C z n d ∧ ¬ SameRow Q e n) ∧
    ∀ r, Aligned Q e r → ¬ SameRow Q r o →
      (∃ d, BJScale Q e o C z r d) ∧
      ∀ d, BJScale Q e o C z r d → ∀ s, Aligned Q e s →
        (BJScale Q e o C z s d ↔ SameRow Q r s ∨ am_mul Q e o r s n) ∧
        (am_mul Q e o r s j → (BJScale Q e o C z s d ↔ SameRow Q r s))

theorem bj_mirror (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (seq : HVSequence Q e o i p C) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (nn : am_mul Q e o n n j) :
    BJMirror Q e o n j C := by
  have grp := an_group w
  have rn := ad_axis w nn
  have ne : ¬ SameRow Q e n := fun eq =>
    am_one_live w (grp.cancel two (grp.reversible.toProbeSum.zero (ra_origin w) e).2 (am_rev eq))
  have diff : ¬ SameRow Q n j := fun eq =>
    ne ((am_cancel w (ri_two_live w two) (am_one_right w rn) nn).mpr eq)
  intro z rz
  obtain ⟨c,t,val⟩ := hv_values w seq rz rz
  have get : ∀ r, Aligned Q e r → ¬ SameRow Q r o → ∃ d, BJScale Q e o C z r d := by
    intro r rr nr
    obtain ⟨u,ur⟩ := ap_divide w rr rn nr
    obtain ⟨_,ru⟩ := grp.reversible.toProbeSum.total r u
    exact (bj_scale w hi seq pn rz rr nr val (aq_comm w ur rr) ru).1
  obtain ⟨d,read⟩ := get e am_unit (am_one_live w)
  refine ⟨⟨d,read,(bj_pair w hi seq pn rz am_unit (am_one_live w) rn val read).mpr
    (.inr am_one_left),ne⟩,?_⟩
  intro r rr nr
  refine ⟨get r rr nr,?_⟩
  intro a ha s rs
  have pair := bj_pair w hi seq pn rz rr nr rs val ha
  exact ⟨pair,fun prod => pair.trans ⟨fun h => h.resolve_right
    (fun x => diff (am_congr w x prod am_refl am_refl)),fun h => .inl h⟩⟩

#print axioms bj_pair
#print axioms BJMirror
#print axioms bj_mirror
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
