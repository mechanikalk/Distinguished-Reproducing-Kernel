import NativeWholeFeedback

/-! A single live source selects the two axial phases. The constant unit stream realizes the converse. -/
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

theorem source_phases (g : DualTests Q e f o) (s : Source Q e U) :
    PhaseTests Q e f o ∧ ∃ i j, i≠j ∧ Plus Q e f i j o ∧
      ∀ x, PhaseImage Q e x ↔ x=i ∨ x=j := by
  obtain ⟨⟨i,gen,_⟩,_⟩ := s
  have h := g.1.geometry
  have c : Abelian Q e f := dilation_order h.spine h.anchor g.2
  exact ⟨phase_tests_iff.mpr ⟨g,i,gen⟩,i,phase_pair h.spine h.anchor c
    (generator_phase h.spine h.anchor c gen)⟩

theorem phase_unit_realized (g : PhaseTests Q e f o) : Continuity.Realized Q e e := by
  obtain ⟨d,i,gi⟩ := phase_tests_iff.mp g
  have p := d.1.geometry.spine
  have a := d.1.geometry.anchor
  have re : Radial Q e e := .inl rfl
  have ops := Seed.moves p.incidence p.moves
  have add := p.incidence.projective_plus p.moves
  have mul := p.incidence.projective_times p.moves
  have emits {j : X} (m : Mark Q e j) :
      Projective.RecGraph Q e e (fun _ _ b => e=b) j e :=
    m.induction (fun k => Projective.RecGraph Q e e (fun _ _ b => e=b) k e)
      (fun _ z => .zero z) (fun _ _ _ prev inc => prev.next inc rfl)
  let V := fun j x => Mark Q e j ∧ x=e
  refine ⟨V,⟨⟨i,gi,⟨X,e,fun _ => e,fun _ => .unit,?_⟩⟩,?_,?_⟩,?_⟩
  · intro j x
    exact ⟨fun h => ⟨e,emits h.1,h.2⟩,fun ⟨_,r,t⟩ => ⟨r.mark,t⟩⟩
  · rintro j _ _ mj _ _ _ _ x y ⟨_,hx⟩ ⟨_,hy⟩ k inc
    subst x
    subst y
    have ro : Radial Q e o := zero_axis p.origin
    have me := depth_unit p
    exact ⟨o,o,o,e,(add _ _ _).mpr (ops.plus_zero re p.origin),
      ⟨o,(projective_star_iff p).mpr (adjoint_conjugate p a (adjoint_zero p)),
        (mul _ _ _).mpr (p.times_zero_left ro)⟩,
      (mul _ _ _).mpr (p.times_zero_left (mj.step inc).radial),
      ⟨e,e,⟨me,p.unit⟩,⟨me,p.unit⟩,(mul _ _ _).mpr (p.unit_left re)⟩,
      (add _ _ _).mpr (ops.commute p.origin (ops.plus_zero re p.origin))⟩
  · refine ⟨X,e,fun _ => e,fun _ => e,?_⟩
    intro j mj x
    exact ⟨fun h => ⟨e,emits mj,h.2.symm⟩,fun ⟨_,_,v⟩ => ⟨mj,v.symm⟩⟩
  · rintro j mj x ⟨_,hx⟩
    subst x
    obtain ⟨k,inc⟩ := ops.sum_exists p.origin mj.radial re
    have t := (add _ _ _).mpr inc
    obtain ⟨_,_,_,inv,_⟩ := p.two_sided_inverse inc.1 (no_return p a mj t)
    exact ⟨_,e,⟨_,t,(mul _ _ _).mpr inv⟩,.inl rfl,.inl rfl⟩

theorem phase_source_iff :
    PhaseTests Q e f o ↔ DualTests Q e f o ∧ ∃ U, Source Q e U := by
  refine ⟨fun g => ?_,fun ⟨d,_,s⟩ => (source_phases d s).1⟩
  obtain ⟨U,s,_⟩ := phase_unit_realized g
  exact ⟨(phase_tests_iff.mp g).1,U,s⟩

theorem phase_realized_iff :
    PhaseTests Q e f o ↔ DualTests Q e f o ∧ ∃ x, Continuity.Realized Q e x :=
  ⟨fun g => ⟨(phase_tests_iff.mp g).1,e,phase_unit_realized g⟩,
   fun ⟨d,_,_,s,_⟩ => (source_phases d s).1⟩

theorem covered_phases (g : DualTests Q e f o) (h : Continuity.Cover Q e) :
    PhaseTests Q e f o ∧ ∃ i j, i≠j ∧ Plus Q e f i j o ∧
      ∀ x, PhaseImage Q e x ↔ x=i ∨ x=j := by
  obtain ⟨_,v,_,rv,_,edge⟩ := g.1.geometry.anchor
  rcases h v e rv (.inl rfl) edge with ⟨_,s,_⟩|⟨_,s,_⟩
  · exact source_phases g s
  exact source_phases g s

#print axioms source_phases
#print axioms phase_unit_realized
#print axioms phase_source_iff
#print axioms phase_realized_iff
#print axioms covered_phases
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
