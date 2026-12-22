import AbcLayerPeak
import AbcLayerWidth
import AbcLayerBound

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

/-- Count the distinct primes only after all their powers have
    been bounded. Their positive positions in the progression
    are distinct. -/
def AbcLayerSize (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ d h V Y B, IntrinsicSum Q e e d → rc_count Q e o h → rc_count Q e o V →
    rc_count Q e o Y → (¬ SameRow Q Y o) → rc_count Q e o B → (¬ SameRow Q B o) →
    AbcLayerSequence Q e o d h Y B →
    (∀ p, CountPrime Q e o p → CountDvd Q e o p B → CongruentCount Q e o V p e) →
    (∀ p s a, CountPrime Q e o p → rpow_at Q e o p s a →
      CountDvd Q e o a B → Within Q e o a Y) ∧
    ∃ r t u z, AbcRadical Q e o B r ∧ CountLength Q e o r t ∧
      rpow_at Q e o Y t u ∧ am_mul Q e o t V z ∧ Within Q e o B u ∧ Smaller Q e o z Y

theorem abc_layer_size (w : rw_marked Q e o f M D P) : AbcLayerSize Q e o := by
  intro d h V Y B two hh hV hY nY hB nB seq good
  have top : ∀ p s a, CountPrime Q e o p → rpow_at Q e o p s a →
      CountDvd Q e o a B → Within Q e o a Y :=
    fun _ _ _ => abc_layer_peak w two hh hY nY hB nB seq
  obtain ⟨r,rad⟩ := abc_radical_exists w hB nB
  obtain ⟨t,len⟩ := tally_exists w (length_weight w) rad.1
    ((abc_radical_iff w hB nB).mp rad).2.1
  have ht := tally_output w (length_weight w) len
  obtain ⟨u,Yt,_⟩ := abc_power w hY nY ht
  obtain ⟨z,_,tV⟩ := cd_mul w ht hV
  exact ⟨top,r,t,u,z,rad,len,Yt,tV,abc_layer_bound w hY nY hB nB top rad len Yt,
    abc_layer_width w hV hY nY hB nB rad len tV (fun p hp pB =>
      ⟨top p e p hp (rpow_one w (cd_axis w hp.1)) pB,good p hp pB⟩)⟩

#print axioms AbcLayerSize
#print axioms abc_layer_size
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
