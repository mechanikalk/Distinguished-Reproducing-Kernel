import NativeAxialSelectionProbe
import NativeAxialSelectionCayley
import NativeAxialSelectionChange
import NativeAxialSelectionSplit
import NativeAxialSelectionFixed
import NativeAxialSelectionRoots

/-! A binary incidence test on rays and exactly two quarter-turn images force all products to commute. No measurement graph or multiplication is an input to either test. -/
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
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

theorem phase_forces (p : Spine Q e f o) (anc : Anchor Q e) (s : RadialProbe Q e)
    (t : TwoPhases Q e) : Abelian Q e f := by
  obtain ⟨i,j,ai,aj,_,only⟩ := t
  have qi := (phase_image_iff p anc).mp ai
  obtain ⟨_,a,ij,n⟩ := id qi
  obtain ⟨_,d,_⟩ := (phase_image_iff p anc).mp aj
  have c : ScalarCentre Q e f i := fun m =>
    phase_centre p anc qi d.radial only (fun b k => (radial_probe_unit p anc).mp s a ij b k) m
  have norms : NormsCentral Q e f := by
    intro x y u z w ax xu _ zy
    refine skew_total p (product_axis xu) ?_ qi c zy
    intro v r b g
    refine skew_commute p (product_axis xu) ?_ b g
    intro k l e' m
    obtain ⟨_,kz,zk⟩ := (radial_probe_unit p anc).mp s e' m ax xu
    exact ⟨_,zk,kz⟩
  exact fun {_ _ _} v => centre_abelian p norms a (phase_distinct p anc a ij n) c v

theorem phase_reverse (p : Spine Q e f o) (a : Adjoint Q e f x y)
    (u : Times Q e f x y e) (s : Plus Q e f x y o) : AxialPhase Q e f o y := by
  have nx := (live_factors p ((p.incidence.projective_times p.moves _ _ _).mpr u) p.unit).1
  obtain ⟨_,_,_,_,v,k⟩ := p.two_sided_inverse a.radial nx
  obtain rfl := k _ (.inl u)
  exact ⟨_,a.reverse p,v,(Seed.moves p.incidence p.moves).commute p.origin s⟩

theorem phase_pair (p : Spine Q e f o) (anc : Anchor Q e) (c : Abelian Q e f)
    (q : AxialPhase Q e f o i) :
    ∃ j, i≠j ∧ Plus Q e f i j o ∧ ∀ x, PhaseImage Q e x ↔ x=i ∨ x=j := by
  obtain ⟨j,a,m,t⟩ := id q
  have eq (x : X) := phase_image_iff (x:=x) p anc
  refine ⟨j,phase_distinct p anc a m t,t,fun x => (eq x).trans ?_⟩
  constructor
  · rintro ⟨_,b,z,k⟩
    have d : SamePolynomial Q e f i x := ⟨_,_,_,_,a,b,m,z,t,k⟩
    exact (central_roots p (fun v => c v) d).imp Eq.symm (fun h => adjoint_unique p h a)
  rintro (rfl|rfl)
  · exact q
  exact phase_reverse p a m t

theorem phases_iff (p : Spine Q e f o) (anc : Anchor Q e) :
    RadialProbe Q e ∧ TwoPhases Q e ↔ Abelian Q e f ∧ ∃ i, Generator Q e i := by
  constructor
  · rintro ⟨s,t⟩
    obtain ⟨i,_,g,_⟩ := id t
    exact ⟨fun m => phase_forces p anc s t m,i,phase_generator p anc ((phase_image_iff p anc).mp g)⟩
  rintro ⟨c,i,g⟩
  obtain ⟨j,n,_,only⟩ := phase_pair p anc c (generator_phase p anc c g)
  refine ⟨(radial_probe_unit p anc).mpr ?_,i,j,(only i).mpr (.inl rfl),
    (only j).mpr (.inr rfl),n,fun x => (only x).mp⟩
  intro i j x u t a _ _ v
  obtain ⟨_,m⟩ := p.product a.radial (product_axis v)
  exact ⟨_,m,c m⟩

#print axioms phase_forces
#print axioms phase_reverse
#print axioms phase_pair
#print axioms phases_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
