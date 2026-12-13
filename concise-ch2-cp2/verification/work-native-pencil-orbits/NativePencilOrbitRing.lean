import NativePencilOrbitDiagonalSum
import NativePencilOrbitDistribute
import NativePencilOrbitAddition

/-! Division ring laws on the radial carrier before introducing a mirror, a table or a normalization of the unit. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

def RingLaws (Q : X → X → Prop) (e f o : X) :=
  AxisLaws Q e f o ∧ ¬ Opposite Q e f e e ∧
  (∀ a b, Radial Q e a → Radial Q e b → ∃ c, Radial Q e c ∧ Plus Q e f a b c ∧
    ∀ d, Plus Q e f a b d → d=c) ∧
  (∀ a, Radial Q e a → Plus Q e f a o a ∧ ∃ b, Radial Q e b ∧ Plus Q e f a b o) ∧
  (∀ a b c, Plus Q e f a b c → Plus Q e f b a c) ∧
  (∀ a b c u v x y, Plus Q e f a b u → Plus Q e f b c v →
    Plus Q e f u c x → Plus Q e f a v y → x=y) ∧
  (∀ a b c x u v w, Plus Q e f a b c → Times Q e f a x u →
    Times Q e f b x v → Times Q e f c x w → Plus Q e f u v w)

theorem Spine.ring (p : Spine Q e f o) : RingLaws Q e f o := by
  have m := Seed.moves p.incidence p.moves
  refine ⟨p.arithmetic,p.not_two,?_,?_,fun _ _ _ => m.commute p.origin,
    fun _ _ _ _ _ _ _ => p.plus_assoc,fun _ _ _ _ _ _ _ => p.right_dist⟩
  · intro a b ra rb
    obtain ⟨c,s⟩ := m.sum_exists p.origin ra rb
    exact ⟨c,s.1,s,fun _ t => p.incidence.single p.moves t s⟩
  · intro a ra
    obtain ⟨b,s⟩ := m.solve p.origin ra (zero_axis p.origin)
    exact ⟨m.plus_zero ra p.origin,b,
      ((p.incidence.projective_plus p.moves _ _ _).mpr s).2.1,s⟩

#print axioms RingLaws
#print axioms Spine.ring
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
