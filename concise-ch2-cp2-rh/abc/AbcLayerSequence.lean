import AbcLayerProduct
import AbcLayerRead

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
variable {A B C E F H I J K L R S T U V W Y Z : X}

/-- Follow one base B from Y through every inner degree r = 2^t.
    The later index can be any j with j+1 at least 2r(h+1).
    Each cutoff uses its own least input. -/
def AbcLayerSequence (Q : X → X → Prop) (e o d h Y B : X) : Prop :=
  ∀ t r T i j l H W A, rpow_at Q e o d t r → IntrinsicSum Q r r T →
    IntrinsicSum Q h e i → rc_count Q e o j → IntrinsicSum Q j e l →
    am_mul Q e o T i H → Within Q e o H l →
    rpow_at Q e o Y T W → rpow_at Q e o B r A →
    AbcLayerRead Q e o j W A

/-- The product certificate works for the entire sequence.
    Its construction index J may be smaller than h. -/
theorem abc_layer_sequence (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d)
    (hJ : rc_count Q e o J) (nJ : ¬ SameRow Q J o)
    (hh : rc_count Q e o h) (Jh : Within Q e o J h)
    (hB : rc_count Q e o B) (nB : ¬ SameRow Q B o)
    (hY : rc_count Q e o Y) (prod : AbcFirstProduct Q e o d J u Y B) :
    AbcLayerSequence Q e o d h Y B := by
  intro t r T i j l H W A dr rr hi hj jl Ti Hl YW BA
  have hW := abc_power_count w hY YW
  obtain ⟨x,first⟩ := abc_first_exists w hj hW
  apply (abc_layer_read w hj hW first (abc_power_count w hB BA) (abc_power_live w hB nB BA)).mp
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨s,ts⟩ := plus t e
  have dT := rpow_succ dr ts ((ri_double w two).mpr rr)
  obtain ⟨p,m,hp,_,dp,_,_,tower⟩ := abc_first_tower w two (rc_succ (rpow_count dr) ts)
  obtain ⟨k,hk,_,grow,degree⟩ := tower J hJ nJ
  obtain ⟨n,Jn⟩ := plus J e
  obtain ⟨b,kb,pn⟩ := degree n Jn
  have ni : Within Q e o n i := by
    obtain ⟨a,ha,Ja⟩ := Jh
    exact ⟨a,ha,an_swap w (az_rotate w (an_swap w Ja) Jn hi)⟩
  have pi := am_move w Ti (rpow_unique w dT dp) am_refl am_refl
  have bH := abc_mul_mono w hp (rc_succ hh hi) (abc_within_self w p) ni pn pi
  have kj := abc_first_narrow_cancel w (an_swap w kb) (an_swap w jl) (within_trans w bH Hl)
  have rp := (ag_rows w am_refl am_refl (rpow_unique w dT dp)).mp rr
  have Yp := rpow_move w YW am_refl (rpow_unique w dT dp) am_refl
  have hr := abc_power_count w (rc_succ (count_one w) two) dr
  exact abc_layer_product w hj hk hY hr prod rp grow kj Yp first.1 first.2.1
    ((first.2.2 x first.1).mpr (cd_self w first.1)) BA

#print axioms AbcLayerSequence
#print axioms abc_layer_sequence
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
