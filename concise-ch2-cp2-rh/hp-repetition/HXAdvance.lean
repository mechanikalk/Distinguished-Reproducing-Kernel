import HXScale
import HXSource
import HXTurn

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
variable {U H V G Y J K Z U₁ H₁ V₁ G₁ U₂ H₂ V₂ G₂ A B R S T N : X}

/-- Keep the diagonal comparison at the present step and one further
    ordinary step. The latter acts on the changes without a second source. -/
def HXInvariant (Q : X → X → Prop) (e o z n a u h v g U H V G : X) : Prop :=
  am_mul Q e o z v h ∧
  (∀ t, IntrinsicSum Q U G t → am_mul Q e o a v t) ∧
  ∀ y k, NormStep Q e o z n v g y k → IntrinsicSum Q u v y ∧
    ∀ r s t l b, NormStep Q e o z n U H r s → NormStep Q e o z n V G t l →
      IntrinsicSum Q r l b → am_mul Q e o a y b

theorem hx_initial (w : rw_marked Q e o f M D P)
    (rz : Aligned Q e z) (rn : Aligned Q e n) (ao : SameRow Q a o) :
    HXInvariant Q e o z n a e o o e o o o o := by
  have oo := ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).2
  have blank : NormStep Q e o z n o o o o :=
    ⟨o,o,am_zero_right w rz,oo,am_zero_right w rn,oo⟩
  refine ⟨am_zero_right w rz,fun _ sum =>
    am_move w am_zero_left (am_rev ao) am_refl ((an_group w).single oo sum),?_⟩
  intro y k step
  refine ⟨hx_second w rz rn y k step,?_⟩
  intro r s t l b left right sum
  have ro := (hj_step_unique w left blank am_refl am_refl).1
  have lo := (hj_step_unique w right blank am_refl am_refl).2
  exact am_move w am_zero_left (am_rev ao) am_refl
    ((an_group w).single oo ((ag_rows w ro lo am_refl).mp sum))

/-- In each of the two tests, advancing the changes adds exactly
    one copy of the corresponding position. -/
theorem hx_advance (w : rw_marked Q e o f M D P)
    (rz : Aligned Q e z) (rn : Aligned Q e n)
    (prior : HXInvariant Q e o z n a u h v g U H V G) (inc : IntrinsicSum Q a e c)
    (one : HVStep Q e o z n u h U H x j U₁ H₁)
    (two : HVStep Q e o z n v g V G y k V₁ G₁) :
    HXInvariant Q e o z n c x j y k U₁ H₁ V₁ G₁ := by
  have add := (an_group w).reversible.toProbeSum.total
  have step := norm_step_total w rz rn
  obtain ⟨r,s,left⟩ := step U H
  obtain ⟨t,l,right⟩ := step V G
  obtain ⟨_,mid⟩ := add r l
  obtain ⟨uv,further⟩ := prior.2.2 y k two.1
  have ay := further r s t l _ left right mid
  have pair := hx_turn w one.1 two.1 prior.1 uv
  have ru := hx_shift w one left
  have tv := hx_shift w two right
  refine ⟨pair.1,fun _ sum => hx_increment w inc ay
    (raq_medial w ru.1 tv.2 mid uv sum),?_⟩
  intro b m next
  have xy := pair.2 b m next
  refine ⟨xy,?_⟩
  intro R S T N d first last total
  obtain ⟨r',s',row⟩ := step r s
  obtain ⟨t',l',col⟩ := step t l
  obtain ⟨_,base⟩ := add U G
  obtain ⟨_,final⟩ := add r' l'
  have ab := hx_next w two.1 next left right row col base mid final (prior.2.1 _ base) ay
  obtain ⟨_,_,uu⟩ := step u u
  obtain ⟨_,_,vv⟩ := step v v
  have source := hx_source w one.1 prior.1 uv xy uu vv
  exact hx_increment w inc ab (raq_medial w (hx_add w row uu first ru.1 ru.2).1
    (hx_add w col vv last tv.1 tv.2).2 final source total)

#print axioms HXInvariant
#print axioms hx_initial
#print axioms hx_advance
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
