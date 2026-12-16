import NativeWholeRepeat

/-! A single occupied cell with live output and a unique output row
forces commutative multiplication under pointwise regeneration. -/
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
variable {B : X → Prop}

def Decisive (K : X → X → X → Prop) :=
  ∃ x y z, K x y z ∧ ¬ Origin (KernelEdges K) z ∧
    ∀ w, K x y w → SameRow (KernelEdges K) w z

theorem retained_at (site : IncidenceSite (KernelEdges K) e f o) (g : Populated K)
    (eq : Agree K (Evolve (KernelEdges K) e f o B)) : Retained K e f o B := by
  obtain ⟨x,y,z,k⟩ := g
  exact ⟨site,⟨x,y,z,(eq x y z).mp k⟩,fun u v w => (eq u v w).mpr⟩

theorem Retained.unit_input (g : Retained K e f o B) : ConstantRow K o e := by
  obtain ⟨_,_,_,h,t,_,tick,stop,_,run⟩ := g.2.1
  have p := g.spine
  have stay := panel_left p (p.unit_left (show Radial (KernelEdges K) e e from .inl rfl))
  exact fun y => g.2.2 o y e ⟨h,t,e,tick,stop,(shift_entry p o y e).mpr (p.origin_form y),
    (g.positive tick stop run).loops stay stay⟩

/- Keep the clock panel fixed and extend the other panel inside its
last step. Every resulting output occurs at the very same input. -/
theorem Retained.pin_cell (g : Retained K e f o B)
    (cell : Evolve (KernelEdges K) e f o B x y z) (nz : ¬ Origin (KernelEdges K) z)
    (only : ∀ w, K x y w → SameRow (KernelEdges K) w z) : Abelian (KernelEdges K) e f := by
  obtain ⟨h,t,b,tick,stop,row,run⟩ := cell
  rcases run.last with init|⟨_,_,path,last,clock⟩
  · exact (g.not_initial (init.2 ▸ stop)).elim
  obtain ⟨_,_,_,_,_,_,grid,_⟩ := id last
  have p := g.spine
  apply pin_at_abelian p grid.1 nz
  intro w loop
  have out := path.step (panel_trans p last loop) clock
  exact p.axis grid.1 (only w (g.2.2 x y w ⟨h,t,b,tick,stop,row,out⟩))

theorem datum_functional (d : Datum K e f o) :
    ∀ x y z w, K x y z → K x y w → z=w := by
  obtain ⟨p,a,c,v⟩ := datum_iff.mp d
  intro x y z w l r
  obtain ⟨_,_,_,only⟩ := dual_value p a c true x y
  exact (only z ((v x y z).mp l)).trans (only w ((v x y w).mp r)).symm

theorem decisive_iff : IncidenceSite (KernelEdges K) e f o ∧ Decisive K ∧
    Agree K (Regenerate K e f o) ↔ Datum K e f o := by
  constructor
  · rintro ⟨site,⟨x,y,z,k,nz,only⟩,eq⟩
    have g := retained_at site ⟨x,y,z,k⟩ eq
    have c : Abelian (KernelEdges K) e f := g.pin_cell ((eq x y z).mp k) nz only
    have tests : DualTests (KernelEdges K) e f o :=
      ⟨plane_tests (spine_geometry g.spine g.anchor),(dilation_abelian g.spine g.anchor).mpr c⟩
    have renew : Agree K (Reapply K e f o) :=
      fun u v w => (eq u v w).trans (regenerate_renew g.spine g.anchor u v w)
    exact reapply_iff.mpr
      ⟨survey_change (renew_output tests).1 (fun u v w => (renew u v w).symm),renew⟩
  intro d
  obtain ⟨s,reapply⟩ := reapply_iff.mp d
  have row := s.near.unit_row e
  refine ⟨datum_incidence d,⟨o,e,e,row,d.spine.unit,?_⟩,fun x y z =>
    (reapply x y z).trans (regenerate_renew d.spine d.anchor x y z).symm⟩
  intro w k
  obtain rfl := datum_functional d o e w e k row
  exact fun _ => Iff.rfl

theorem functional_iff : IncidenceSite (KernelEdges K) e f o ∧
    (Populated K ∧ ∀ x y z w, K x y z → K x y w → z=w) ∧
    Agree K (Regenerate K e f o) ↔ Datum K e f o := by
  constructor
  · rintro ⟨site,⟨live,one⟩,eq⟩
    have g := retained_at site live eq
    have cell := g.unit_input e
    refine decisive_iff.mp ⟨site,⟨o,e,e,cell,g.spine.unit,?_⟩,eq⟩
    intro w k
    obtain rfl := one o e w e k cell
    exact fun _ => Iff.rfl
  intro d
  obtain ⟨site,⟨x,y,z,k,_⟩,eq⟩ := decisive_iff.mpr d
  exact ⟨site,⟨⟨x,y,z,k⟩,datum_functional d⟩,eq⟩

#print axioms Decisive
#print axioms retained_at
#print axioms Retained.unit_input
#print axioms Retained.pin_cell
#print axioms datum_functional
#print axioms decisive_iff
#print axioms functional_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
