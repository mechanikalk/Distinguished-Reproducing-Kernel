import ThermalPairTransfer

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

/-- Each channel is measured on the same two mode pairs.
    The first forms add to their product, and three times the
    sum of the second forms is four times their product. -/
theorem thermal_pair_channels (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (four : am_mul Q e o r r c) (nine : am_mul Q e o s s d)
    (ab : IntrinsicSum Q a b e) (ra : am_mul Q e o r a i) (rb : am_mul Q e o r b j)
    (sq : am_mul Q e o s q i) (sp : am_mul Q e o s p j)
    (xb : am_mul Q e o x b e) (ya : am_mul Q e o y a e)
    (qu : IntrinsicSum Q q u e) (pv : IntrinsicSum Q p v e)
    (wu : am_mul Q e o W u e) (zv : am_mul Q e o z v e)
    (xy : am_mul Q e o x y F) (wz : am_mul Q e o W z G) :
    IntrinsicSum Q x y F ∧
    (∃ m l, IntrinsicSum Q W z m ∧ am_mul Q e o s m l ∧ am_mul Q e o c G l) ∧
    (∃ l, IntrinsicSum Q q p l ∧ am_mul Q e o s l r) ∧
    ∃ U V h t, am_mul Q e o F U e ∧ am_mul Q e o G V e ∧
      am_mul Q e o c U h ∧ IntrinsicSum Q s h t ∧ am_mul Q e o d V t := by
  obtain ⟨l,add⟩ := (an_group w).reversible.toProbeSum.total x y
  have fl := thermal_inverse_sum w xb ya xy (an_swap w ab) add
  have lf := am_congr w fl (am_one_right w (ad_axis w fl)) am_refl am_refl
  obtain ⟨U,af,_⟩ := am_total w (ad_axis w (am_reverse w ya)) b
  obtain ⟨V,ug,_⟩ := am_total w (ad_axis w (am_reverse w wu)) v
  have fu := aq_quad w xb ya xy (aq_comm w af (ad_axis w (am_reverse w xb))) am_one_left
  have gv := aq_quad w wu zv wz ug am_one_left
  obtain ⟨⟨k,uv,sk⟩,h,t,cu,sh,dv⟩ :=
    thermal_pair_spreads w two three four nine ab ra rb sq sp qu pv af ug
  obtain ⟨m,sum⟩ := (an_group w).reversible.toProbeSum.total W z
  have gm := thermal_inverse_sum w wu zv wz uv sum
  obtain ⟨l',sm,_⟩ := am_total w (ad_axis w sq) m
  have cg := aq_comm w (raq_cross w sk gm sm) (am_closed w four (ad_axis w four))
  obtain ⟨n,qp⟩ := (an_group w).reversible.toProbeSum.total q p
  obtain ⟨b',sb,_⟩ := am_total w (ad_axis w sq) n
  have br := (an_group w).single (ag_distrib w qp sq sp sb)
    (ag_distrib w ab ra rb (am_one_right w (ad_axis w ra)))
  exact ⟨(ag_rows w am_refl am_refl lf).mp add,⟨m,l',sum,sm,cg⟩,
    ⟨n,qp,am_move w sb am_refl am_refl br⟩,U,V,h,t,fu,gv,cu,sh,dv⟩

#print axioms thermal_pair_channels
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
