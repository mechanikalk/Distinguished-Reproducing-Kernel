import NativeTriangleBase

/-! Left multiplication by a unit-norm scalar extends to a ray-preserving
incidence correspondence. Central norms suffice to turn every such
correspondence into a symmetry of the comparison graph. -/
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


variable {D : X → X → Prop}

theorem left_bridge (h : FactorGeometry Q e f o)
    (ai : Adjoint Q e f i j) (ij : Times Q e f i j e) :
    ∃ D, Bridge Q Q D ∧ (∀ {x y}, D x y → Radial Q x y) ∧
      ∀ {x y}, Times Q e f i x y → D x y := by
  have p := h.spine
  have ni := (live_factors p ((p.incidence.projective_times p.moves _ _ _).mpr ij) p.unit).1
  obtain ⟨_,d,mo,di⟩ := p.normalize ai.radial ni
  have g := phase_radial p d mo (unit_parallel_bridge p h.anchor d mo di ai ij)
  refine ⟨_,g,fun l => l.1,?_⟩
  intro x y xy
  refine ⟨?_,_,p.parallel_at d mo di xy,fun _ => Iff.rfl⟩
  have rx := (product_axes xy).2
  rcases p.split rx with hx|nx
  · obtain rfl := p.pin hx
    obtain rfl := p.incidence.rays.single xy (p.times_zero_right ai.radial)
    exact .inl rfl
  exact (p.pencil rx nx _).mpr (product_axis xy)

theorem left_transport (h : FactorGeometry Q e f o) (vA : RowGraph Q e f o A)
    (m : NormsCentral Q e f) (ai : Adjoint Q e f i j) (ij : Times Q e f i j e)
    (d : Generation.Parallel Q D) (mo : D o o) (di : D e i) : Transport A D := by
  have p := h.spine
  refine (marked_symmetry h vA D).mpr ⟨unit_parallel_bridge p h.anchor d mo di ai ij,?_⟩
  intro x y dx z
  obtain ⟨_,r,xx,_⟩ := pair_value p x x
  obtain ⟨_,_,a,sq⟩ := diagonal_square p h.anchor xx
  obtain ⟨_,ti⟩ := p.product r ai.radial
  have yy := pair_move p d d mo mo di di ai dx dx xx (m a sq ai.radial ti)
    (p.associate ti ij (p.unit_right r))
  obtain ⟨_,l,k⟩ := (marks_origin h vA xx yy).mpr rfl
  have one {u v} (b : A o u z) (c : A o u v) : z=v := by
    obtain ⟨_,_,meas,_⟩ := h.arithmetic.values o u
    have unique := measurement_values (A:=A) h meas
    rcases vA with g|g
    · exact ((unique.1 g z).mp b).trans ((unique.1 g v).mp c).symm
    exact ((unique.2 g z).mp b).trans ((unique.2 g v).mp c).symm
  exact ⟨fun b => (one b l).symm ▸ k,fun b => (one b k).symm ▸ l⟩

theorem radial_transport (h : FactorGeometry Q e f o) (vA : RowGraph Q e f o A)
    (m : NormsCentral Q e f) (d : Bridge Q Q D) (r : ∀ {x y}, D x y → Radial Q x y) :
    Transport A D := by
  have p := h.spine
  obtain ⟨_,di⟩ := d.left e
  obtain ⟨_,ai⟩ := adjoint_exists p (r di)
  obtain ⟨_,ij⟩ := p.product ai.radial ai.1
  obtain rfl := pair_unique p (line_pair p ai.radial ai ij) (image_norm p h.anchor d di)
  exact left_transport h vA m ai ij (phase_parallel p d r) (p.bridge_pin d) di

theorem left_isometry (h : FactorGeometry Q e f o) (vA : RowGraph Q e f o A)
    (m : NormsCentral Q e f) (ai : Adjoint Q e f i j) (ij : Times Q e f i j e) :
    ∃ D, Transport A D ∧ ∀ {x y}, Times Q e f i x y → D x y := by
  obtain ⟨_,d,r,k⟩ := left_bridge h ai ij
  exact ⟨_,radial_transport h vA m d r,k⟩

#print axioms left_bridge
#print axioms left_transport
#print axioms radial_transport
#print axioms left_isometry
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
