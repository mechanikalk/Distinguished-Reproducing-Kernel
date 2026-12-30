import AbcFoldLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f c r d l V A L D' R Y : X}

/-- Multiplying the bound at twice the index by c gives
    c X'² ≤ D' Y². Since D' is smaller than c, X' cannot exceed Y. -/
theorem abc_direct_absorb (w : rw_marked Q e o f M D P) {X' : X}
    (hc : rc_count Q e o c) (hr : rc_count Q e o r)
    (hV : rc_count Q e o V) (nV : ¬ SameRow Q V o) (hd : rc_count Q e o d)
    (dr : am_mul Q e o d r A) (ll : IntrinsicSum Q l l L)
    (dL : rpow_at Q e o d L D') (high : Smaller Q e o D' c)
    (Vl : rpow_at Q e o V l X') (rl : rpow_at Q e o r l R)
    (Rc : am_mul Q e o R c Y)
    (bound : ∀ P B C, rpow_at Q e o V L P → rpow_at Q e o A L B →
      am_mul Q e o B c C → Within Q e o P C) :
    Within Q e o X' Y := by
  have hX := abc_power_count w hV Vl
  have hR := abc_power_count w hr rl
  have hY := count_mul w hR hc Rc
  have hD := abc_power_count w hd dL
  refine (abc_order w hX hY).resolve_right ?_
  intro YX
  obtain ⟨S,hS,XX⟩ := cd_mul w hX hX
  obtain ⟨T,hT,RR⟩ := cd_mul w hR hR
  obtain ⟨B,hB,DT⟩ := cd_mul w hD hT
  obtain ⟨C,hC,Bc⟩ := cd_mul w hB hc
  have AL := (rpow_product w dr dL (rpow_add w rl rl ll RR)).mpr DT
  have SC := bound S B C (rpow_add w Vl Vl ll XX) AL Bc
  obtain ⟨J,hJ,cc⟩ := cd_mul w hc hc
  obtain ⟨K,hK,TJ⟩ := cd_mul w hT hJ
  obtain ⟨U,_,cS⟩ := cd_mul w hc hS
  obtain ⟨Z,_,DK⟩ := cd_mul w hD hK
  have YY := aq_quad w RR cc Rc Rc TJ
  have cC := raq_cross w Bc cc (am_compose w DT TJ DK)
  exact abc_square_excludes w hD hX (abc_power_live w hV nV Vl) high YX XX YY cS DK hY
    (abc_mul_mono w hc hC (abc_within_self w c) SC cS cC)

#print axioms abc_direct_absorb
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
