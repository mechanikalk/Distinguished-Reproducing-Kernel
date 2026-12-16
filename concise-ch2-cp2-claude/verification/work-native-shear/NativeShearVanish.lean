import NativeShearMatch

/-! A zero form collapses every relay. Conversely a recorded zero forces the form to vanish. -/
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
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}


theorem relay_vanish (p : Spine Q e f o) (h : Projective.form Q e true x y o)
    (r : Relay Q e x y w z) : z=o := by
  obtain ⟨_,_,_,_,_,_,a,t,m⟩ := (relay_iff p).mp r
  obtain ⟨_,_,_,only⟩ := form_value p true x y
  have eq : a=o := (only a t).trans (only o h).symm
  subst a
  obtain ⟨_,_,_,_,_,g,l,k,gz⟩ := (p.incidence.projective_scale p.moves _ _ _).mp m
  obtain rfl := p.incidence.rays.single l (p.times_zero_left g.1)
  obtain rfl := p.incidence.rays.single k (p.times_zero_left g.2.1)
  exact p.incidence.strip _ _ _ p.origin gz

theorem recorded_vanish (s : Start Q e f o) (g : Recorded Q e f x y o) :
    Projective.form Q e true x y o := by
  have p := s.1.spine
  obtain ⟨a,h,t⟩ := (recorded_dual s x y o).mp g
  change Cube Q e a o at t
  obtain ⟨_,u,v⟩ := t
  rcases p.split u.1 with ha|na
  · exact p.pin ha ▸ h
  have mul := p.incidence.projective_times p.moves
  exact (p.product_nonzero (p.product_nonzero na na ((mul _ _ _).mp u)) na
    ((mul _ _ _).mp v) p.origin).elim

#print axioms relay_vanish
#print axioms recorded_vanish
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
