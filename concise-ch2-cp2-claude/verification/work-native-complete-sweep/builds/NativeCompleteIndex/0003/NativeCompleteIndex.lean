import NativeCompleteClassification

/-! The available exponents are exactly the successors of generated points. They have distinct observable diagonal labels. -/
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


variable {M N D : X → X → Prop} {h : X} {B W : X → Prop} {A : X → X → X → X → Prop}

def SuccessorPoint (Q : X → X → Prop) (e j : X) :=
  ∃ k, Mark Q e k ∧ Projective.plus Q e k e j

def AtIndex (Q : X → X → Prop) (e f o j x y z : X) :=
  ∃ b, RowFactor Q e f o x y b ∧ StripPower Q e f b j z

theorem successor_clock (p : Spine Q e f o) (a : Anchor Q e) (c : Abelian Q e f)
    (two : Plus Q e f e e h) (m : SuccessorPoint Q e j) :
    ∃ t, PositiveTrack Q e f o h t ∧ Projective.exponent Q e h j t := by
  obtain ⟨k,mk,inc⟩ := m
  have ar := shear_arithmetic p a c
  obtain ⟨u,ru,s,_⟩ := ar.iterate two.1 mk
  have prev := (ar.powers _ _ _).mp s
  obtain ⟨t,step⟩ := p.product ru two.1
  have run := PanelTrack.powers p a c prev prev
  exact ⟨t,⟨u,run,(panel_product p c).mpr step⟩,two.1,
    prev.2.next inc ((p.incidence.projective_times p.moves _ _ _).mpr step)⟩

theorem clock_successor (p : Spine Q e f o) (a : Anchor Q e) (c : Abelian Q e f)
    (two : Plus Q e f e e h) (s : PositiveTrack Q e f o h t) :
    ∃ j, SuccessorPoint Q e j ∧ Projective.exponent Q e h j t := by
  obtain ⟨u,prev,step⟩ := s
  obtain ⟨k,_,g,_⟩ := prev.width p a c two two.1
  obtain ⟨_,inc⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin g.2.mark.radial
    (show Radial Q e e from .inl rfl)
  have plus := (p.incidence.projective_plus p.moves _ _ _).mpr inc
  have mul := (p.incidence.projective_times p.moves _ _ _).mpr ((panel_product p c).mp step)
  exact ⟨_,⟨k,g.2.mark,plus⟩,two.1,g.2.next plus mul⟩

theorem clock_index (p : Spine Q e f o) (a : Anchor Q e) (c : Abelian Q e f)
    (two : Plus Q e f e e h) (clock : Projective.exponent Q e h j t) :
    Agree (AtClock Q e f o h t) (AtIndex Q e f o j) := by
  intro x y z
  apply exists_congr
  intro b
  have step (r : RowFactor Q e f o x y b) :=
    (panel_track_at (z:=z) p a c two (factor_axis p a r) clock).trans
      ((shear_arithmetic p a c).powers b j z).symm
  exact ⟨fun ⟨r,h⟩ => ⟨r,(step r).mp h⟩,fun ⟨r,h⟩ => ⟨r,(step r).mpr h⟩⟩

theorem at_index (d : DualTests Q e f o) (r : SuccessorPoint Q e j) :
    SurveyInput Q (AtIndex Q e f o j) e f o := by
  have p := d.1.geometry.spine
  have a := d.1.geometry.anchor
  have c : Abelian Q e f := (dilation_abelian p a).mp d.2
  obtain ⟨_,two⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin
    (show Radial Q e e from .inl rfl) (.inl rfl)
  obtain ⟨_,s,k⟩ := successor_clock p a c two r
  exact survey_change (at_survey p a c two s) (clock_index p a c two k)

theorem survey_index :
    SurveyInput Q K e f o ↔ DualTests Q e f o ∧
      ∃ j, SuccessorPoint Q e j ∧ Agree K (AtIndex Q e f o j) := by
  refine ⟨fun g => ?_,fun ⟨d,_,r,h⟩ => survey_change (at_index d r)
    (fun _ _ _ => (h _ _ _).symm)⟩
  have b := g.near
  obtain ⟨_,_,two,s,k⟩ := survey_class g
  obtain ⟨_,r,m⟩ := clock_successor b.spine b.anchor b.abelian two s
  have l := clock_index b.spine b.anchor b.abelian two m
  exact ⟨b.tests,_,r,fun x y z => (k x y z).trans (l x y z)⟩

#print axioms SuccessorPoint
#print axioms AtIndex
#print axioms successor_clock
#print axioms clock_successor
#print axioms clock_index
#print axioms at_index
#print axioms survey_index
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
