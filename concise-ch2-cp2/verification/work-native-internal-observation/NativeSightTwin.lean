import NativeSightTwinAction

/-! A symmetry of one measurement works for both. A phase supplies the required displacement. -/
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

theorem sight_symmetry_twin (d : DualTests Q e f o) (v : PencilMeasure Q e f o L)
    (s : SightSymmetry L e f) :
    TwinRepresentative Q e f ∧ ∃ i j, Adjoint Q e f i j ∧ i≠j := by
  obtain ⟨g,inj,onto,ge,gf,⟨u,nu⟩,keep⟩ := s
  let D : X → X → Prop := fun x y => g x=y
  have t : Transport L D :=
    ⟨fun x => ⟨g x,rfl⟩,onto,by rintro x y _ _ rfl rfl; exact keep x y⟩
  obtain ⟨m,a⟩ := sight_transport_twin d v t ge gf ⟨u,g u,rfl,nu⟩
  exact ⟨⟨g,inj,onto,gf,fun x => a (show D x (g x) from rfl)⟩,m⟩

theorem twin_sight_motion (d : DualTests Q e f o) (t : TwinRepresentative Q e f)
    (a : Adjoint Q e f i j) (ne : i≠j) :
    ∃ g, ∀ L, PencilMeasure Q e f o L → SightMotion L e f g := by
  obtain ⟨g,inj,onto,gf,w⟩ := t
  have h := d.1.geometry
  have p := h.spine
  have c : Abelian Q e f := (dilation_abelian p h.anchor).mp d.2
  have ge := adjoint_unique p ((w e).axis p (.inl rfl)) (adjoint_unit p)
  have gi := adjoint_unique p ((w i).axis p a.radial) a
  refine ⟨g,?_⟩
  intro L v
  have r := axial_reflection h (sight_row_graph d v) c
  exact ⟨inj,onto,ge,gf,⟨i,fun k => ne (k.trans gi)⟩,fun x y => r.2.2 (w x) (w y)⟩

theorem sight_symmetry_iff (d : DualTests Q e f o) (v : PencilMeasure Q e f o L) :
    SightSymmetry L e f ↔ TwinRepresentative Q e f ∧ ∃ i j, Adjoint Q e f i j ∧ i≠j := by
  refine ⟨sight_symmetry_twin d v,?_⟩
  rintro ⟨t,_,_,a,ne⟩
  obtain ⟨g,h⟩ := twin_sight_motion d t a ne
  exact ⟨g,h L v⟩

theorem sight_simultaneous (d : DualTests Q e f o) :
    (∃ L, PencilMeasure Q e f o L ∧ SightSymmetry L e f) ↔
      ∃ g, ∀ L, PencilMeasure Q e f o L → SightMotion L e f g := by
  constructor
  · rintro ⟨_,v,s⟩
    obtain ⟨t,_,_,a,ne⟩ := sight_symmetry_twin d v s
    exact twin_sight_motion d t a ne
  rintro ⟨g,h⟩
  have v : PencilMeasure Q e f o (Returned Q e f o) := .inl fun _ _ _ => Iff.rfl
  exact ⟨_,v,g,h _ v⟩

theorem twin_sight_phase (d : DualTests Q e f o) (phase : PhaseImage Q e i)
    (v : PencilMeasure Q e f o L) : TwinRepresentative Q e f ↔ SightSymmetry L e f := by
  have h := d.1.geometry
  obtain ⟨j,a,m,t⟩ := (phase_image_iff h.spine h.anchor).mp phase
  exact ⟨fun r => (sight_symmetry_iff d v).mpr
    ⟨r,i,j,a,phase_distinct h.spine h.anchor a m t⟩,fun s => (sight_symmetry_twin d v s).1⟩

theorem twin_sight_cover (d : DualTests Q e f o) (cov : Continuity.Cover Q e)
    (v : PencilMeasure Q e f o L) : TwinRepresentative Q e f ↔ SightSymmetry L e f := by
  obtain ⟨_,i,_,_,_,pair⟩ := covered_phases d cov
  exact twin_sight_phase d ((pair i).mpr (.inl rfl)) v

#print axioms sight_symmetry_twin
#print axioms twin_sight_motion
#print axioms sight_symmetry_iff
#print axioms sight_simultaneous
#print axioms twin_sight_phase
#print axioms twin_sight_cover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
