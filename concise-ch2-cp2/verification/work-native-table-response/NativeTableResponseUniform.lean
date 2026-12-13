import NativeTableResponseMotion

/-! One ordered reference pair per entry suffices. Every other unit area is forced. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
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

theorem reference_agree (p : Spine Q e f o) (a : Anchor Q e) (c : Abelian Q e f) (k : Reference Q e f K) : Agree K (Dual Q e true) := by
  intro x y z
  obtain ⟨w,_,dw,one⟩ := dual_value p a c true x y
  have v : Volume Q e f x y w := ((signed_equations p a c true).2 x y w).mpr dw
  obtain ⟨r,t,s,t',out⟩ := v
  have support {l} (g : K x y l) : l=w := k.2 x y l g r s w
    ((tangent_iff p a).mpr t) ((tangent_iff p a).mpr t') out
  refine ⟨fun g => (support g).symm ▸ dw,?_⟩
  intro h
  obtain ⟨b,g⟩ := k.1 x y
  exact ((support g).trans (one z h).symm) ▸ g

theorem Reproduces.uniform (h : Reproduces K e f o) :
    UniformArea (KernelEdges K) e f K :=
  agrees_uniform h.spine h.anchor h.comm (reference_agree h.spine h.anchor h.comm h.2)

theorem reproduce_iff : Reproduces K e f o ↔ Datum K e f o :=
  ⟨fun h => ⟨h.1,h.uniform.tests h.spine⟩,fun h => ⟨h.1,h.2.1,h.2.2.1⟩⟩

theorem reproduce_pair : Reproduces K e f o ↔
    ∃ L, Polar.Closure K L e f o ∧ ∀ B, Polar.Closure K B e f o → Agree B L :=
  reproduce_iff.trans Polar.bootstrap

theorem Reproduces.regenerate (h : Reproduces K e f o)
    (ch : Flow.Channel (KernelEdges K) e A) :
    Reproduces (Flow.Signed A true) e f o ∧ Agree K (Flow.Signed A true) ∧
    AreaArithmetic (KernelEdges K) e f A := by
  have d := ((reproduce_iff.mp h).partner.1.single ch)
  exact ⟨reproduce_iff.mpr d.repeatPair.1,d.compact,d.areas⟩

#print axioms reference_agree
#print axioms Reproduces.uniform
#print axioms reproduce_iff
#print axioms reproduce_pair
#print axioms Reproduces.regenerate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
