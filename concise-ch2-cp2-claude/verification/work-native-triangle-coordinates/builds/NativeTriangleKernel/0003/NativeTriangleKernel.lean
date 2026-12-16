import NativeTriangleCommute
import NativeTriangleCubic
import NativeTriangleCubes
import NativeTriangleOpposite

/-! Exact reproduction of either signed kernel by all radial incidence motions characterizes commutativity. Even the compact unit column on the first ray suffices. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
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
variable {e f g i j k x y z w o a b c r s t u v l d m n : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}


def PreservesKernel (Q : X → X → Prop) (K : X → X → X → Prop) :=
  ∀ D, Bridge Q Q D → (∀ {x y}, D x y → Radial Q x y) → Transport K D

def PreservesUnitColumn (Q : X → X → Prop) (K : X → X → X → Prop) (e : X) :=
  ∀ D, Bridge Q Q D → (∀ {x y}, D x y → Radial Q x y) →
    ∀ {i x y z}, D e i → Radial Q e x → D x y → K x e z → K y i z

theorem column_of_kernel (k : PreservesKernel Q K) : PreservesUnitColumn Q K e :=
  fun D d r _ _ _ _ di _ dx t => ((k D d r).2.2 dx di _).mp t

variable (h : FactorGeometry Q e f o)
include h

theorem column_central (col : PreservesUnitColumn Q (Dual Q e true) e) (ai : Adjoint Q e f i j)
    (ij : Times Q e f i j e) : ScalarCentre Q e f i := by
  obtain ⟨_,d,r,act⟩ := left_bridge h ai ij
  have p := h.spine
  intro x y ix
  apply cubes_central p h.anchor ai.radial _ ix
  intro a z az
  refine cube_motion_axis p ai ij ?_ az
  intro x y w xy cube
  exact col _ d r (act (p.unit_right ai.radial)) (product_axes xy).2 (act xy) cube

theorem column_invariance (col : PreservesUnitColumn Q (Dual Q e true) e) : RadialInvariance Q := by
  intro D d r
  have p := h.spine
  obtain ⟨_,di⟩ := d.left e
  obtain ⟨_,ai⟩ := adjoint_exists p (r di)
  obtain ⟨_,ij⟩ := p.product ai.radial ai.1
  obtain rfl := pair_unique p (line_pair p ai.radial ai ij) (image_norm p h.anchor d di)
  have m := phase_parallel p d r
  have pin := p.bridge_pin d
  refine ⟨d.left,d.right,?_⟩
  intro x y u v dx dy
  obtain ⟨_,rt,xy,_⟩ := pair_value p x y
  obtain ⟨_,it⟩ := p.product ai.radial rt
  have ti := column_central h col ai ij it
  have uv := pair_move p m m pin pin di di ai dx dy xy it
    (p.associate ti ij (p.unit_right rt))
  exact (probe_equal p xy uv).mpr rfl

theorem invariant_kernel (g : RadialInvariance Q) (sign : Bool) :
    PreservesKernel Q (Dual Q e sign) := by
  intro D d r
  have m := g D d r
  exact ⟨m.1,m.2.1,fun l t =>
    dual_probes h.spine sign (fun _ _ _ => Iff.rfl) _ _ _ _ (m.2.2 l t)⟩

theorem column_iff : PreservesUnitColumn Q (Dual Q e true) e ↔ RadialInvariance Q :=
  ⟨column_invariance h,fun g => column_of_kernel (invariant_kernel h g true)⟩

theorem kernel_invariance_iff (sign : Bool) :
    PreservesKernel Q (Dual Q e sign) ↔ RadialInvariance Q := by
  refine ⟨fun k => column_invariance h (column_of_kernel ?_),fun g => invariant_kernel h g sign⟩
  intro D d r
  cases sign
  · exact (signed_transport_iff h.spine d).mp (k D d r)
  exact k D d r

theorem signed_invariance (sign : Bool) :
    PreservesKernel Q (Dual Q e sign) ↔ Abelian Q e f :=
  (kernel_invariance_iff h sign).trans (invariance_iff h)

#print axioms PreservesKernel
#print axioms PreservesUnitColumn
#print axioms column_of_kernel
#print axioms column_central
#print axioms column_invariance
#print axioms invariant_kernel
#print axioms column_iff
#print axioms kernel_invariance_iff
#print axioms signed_invariance
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
