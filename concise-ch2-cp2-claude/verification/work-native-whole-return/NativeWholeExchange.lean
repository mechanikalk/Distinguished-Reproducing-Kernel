import NativeCompleteBook

/-! The exchange of the two marked directions preserves all probe readings.
It reverses the order of the two summands while keeping each product ordered. -/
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

theorem probe_exchange (p : Spine Q e f o) :
    ∃ D, ProbeSymmetry Q D ∧ D e f ∧ D f e := by
  obtain ⟨D,m,ef,fe,fix⟩ := p.exchange
  refine ⟨D,⟨m.left,m.right,?_⟩,ef,fe⟩
  intro x y u v xu yv
  obtain ⟨_,_,gx⟩ := p.cover x
  obtain ⟨_,_,gy⟩ := p.cover y
  have gu := p.exchange_grid m ef fe fix gx xu
  have gv := p.exchange_grid m ef fe fix gy yv
  obtain ⟨_,i⟩ := adjoint_exists p gy.1
  obtain ⟨_,j⟩ := adjoint_exists p gy.2.1
  obtain ⟨_,l⟩ := p.product gx.1 i.1
  obtain ⟨_,r⟩ := p.product gx.2.1 j.1
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨_,s⟩ := ops.sum_exists p.origin (product_axis l) (product_axis r)
  exact (probe_equal p (pair_grid p gx gy i j l r s)
    (pair_grid p gu gv j i r l (ops.commute p.origin s))).mpr rfl

theorem probe_reflexive (Q : X → X → Prop) (x : X) :
    ∃ D, ProbeSymmetry Q D ∧ D x x := by
  refine ⟨Eq,⟨fun _ => ⟨_,rfl⟩,fun _ => ⟨_,rfl⟩,?_⟩,rfl⟩
  rintro _ _ _ _ rfl rfl
  exact fun _ _ => Iff.rfl

#print axioms probe_exchange
#print axioms probe_reflexive
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
