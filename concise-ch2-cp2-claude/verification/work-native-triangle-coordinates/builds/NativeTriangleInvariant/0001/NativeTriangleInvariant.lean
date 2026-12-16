import NativeTriangleRigidity

/-! An unmarked symmetry condition. Every incidence correspondence moving each point along its own ray must preserve the complete family of comparison probes. -/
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


def RadialInvariance (Q : X → X → Prop) :=
  ∀ D, Bridge Q Q D → (∀ {x y}, D x y → Radial Q x y) → ProbeSymmetry Q D

def UnitAgreement (Q : X → X → Prop) (e : X) :=
  ∀ D M, Bridge Q Q D → (∀ {x y}, D x y → Radial Q x y) → ProbeSymmetry Q M →
    (∃ a, D e a ∧ M e a) → ∀ {x y z}, Radial Q e x → D x y → M x z → y=z

variable (h : FactorGeometry Q e f o)
include h

theorem abelian_invariance (c : Abelian Q e f) : RadialInvariance Q := by
  intro D d r
  have p := h.spine
  obtain ⟨a,da⟩ := d.left e
  obtain ⟨_,adj⟩ := adjoint_exists p (r da)
  obtain ⟨_,ab⟩ := p.product adj.radial adj.1
  obtain rfl := pair_unique p (line_pair p adj.radial adj ab) (image_norm p h.anchor d da)
  have m := phase_parallel p d r
  have pin := p.bridge_pin d
  refine ⟨d.left,d.right,?_⟩
  intro x y u v dx dy
  obtain ⟨_,rt,xy,_⟩ := pair_value p x y
  obtain ⟨_,ta⟩ := p.product rt adj.radial
  have uv := pair_move p m m pin pin da da adj dx dy xy (c ta)
    (p.associate ta ab (p.unit_right rt))
  exact (probe_equal p xy uv).mpr rfl

theorem invariant_agreement (g : RadialInvariance Q) : UnitAgreement Q e := by
  rintro D M d r m ⟨a,de,me⟩ x y z rx dy mz
  have p := h.spine
  have b := form_bridge p h.anchor ((probe_form_iff p).mp m)
  obtain ⟨u,mu⟩ := b.right y
  have ru := push_radial p (bridge_chain d b.flip) ⟨a,de,me⟩ (show Chain D (Reverse M) x u from
    ⟨y,dy,mu⟩) rx
  have ya := ((probe_symmetry_iff p).mp (g D d r)).2.2 dy de x
  have ux := (((probe_symmetry_iff p).mp m).2.2 mu me x).mpr (ya.mp (p.unit_pair rx))
  obtain rfl := pair_unique p (p.unit_pair ru) ux
  have ry := p.parallel_axis (phase_parallel p d r) (p.bridge_pin d) rx dy
  exact (p.axis ry (b.same_row mz mu)).symm

theorem agreement_units (g : UnitAgreement Q e) (ab : Adjoint Q e f a b)
    (unit : Times Q e f a b e) : ScalarCentre Q e f a := by
  obtain ⟨D,d,r,act⟩ := left_bridge h ab unit
  have p := h.spine
  have m := (probe_symmetry_iff p).mpr (right_pairing p ab unit)
  intro x y ax
  have rx := (product_axes ax).2
  obtain ⟨_,xa⟩ := p.product rx ab.radial
  have eq := g D _ d r m ⟨a,act (p.unit_right ab.radial),RightScale.axis p (p.unit_left ab.radial)⟩
    rx (act ax) (RightScale.axis p xa)
  exact eq.symm ▸ xa

#print axioms RadialInvariance
#print axioms UnitAgreement
#print axioms abelian_invariance
#print axioms invariant_agreement
#print axioms agreement_units
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
