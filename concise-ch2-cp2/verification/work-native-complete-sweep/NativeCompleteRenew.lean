import NativeCompleteDegree

/-! Build the label table directly from incidence. The clock is the self-comparison of the unit and its endpoint is determined by exhausting the directions. -/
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

def Renew (Q : X → X → Prop) (e f o x y z : X) :=
  ∃ h t, RowFactor Q e f o e e h ∧ Exhaustion Q e f o t ∧ AtClock Q e f o h t x y z

def Reapply (K : X → X → X → Prop) (e f o : X) :=
  Renew (KernelEdges K) e f o

theorem renew_clock (p : Spine Q e f o) (a : Anchor Q e) (c : Abelian Q e f)
    (two : Plus Q e f e e h) (run : Exhaustion Q e f o t) :
    Agree (Renew Q e f o) (AtClock Q e f o h t) := by
  have step := p.unit_form two
  obtain ⟨_,_,_,one⟩ := form_value p true e e
  obtain ⟨_,_,last⟩ := exhaustion_unique p a c
  intro x y z
  refine ⟨?_,fun r => ⟨h,t,(row_factor p a e e h).mpr step,run,r⟩⟩
  rintro ⟨k,w,g,r,m⟩
  obtain rfl := (one k ((row_factor p a _ _ _).mp g)).trans (one h step).symm
  obtain rfl := (last w r).trans (last t run).symm
  exact m

theorem renew_fixed (g : SurveyInput Q K e f o) :
    Agree K (Renew Q e f o) ↔ OrbitReturn Q K e f o := by
  have u := g.near
  have p := u.spine
  obtain ⟨_,h,t,r⟩ := u.2.2.2
  have two := shifted_increment p (slide_relation r.1) r.2.1 (.inl rfl) r.2.2.1
  refine Iff.trans ?_ (return_clock g r).symm
  constructor
  · intro eq
    obtain ⟨s,stop,_,_⟩ := end_exists p u.anchor u.abelian two
    have w := (exhaustion_iff p u.anchor u.abelian s).mpr stop.1
    have l := (renew_clock p u.anchor u.abelian two w e e t).mp
      ((eq e e t).mp ((r.diagonal u t).mpr rfl))
    have pos : PositiveTrack Q e f o h s := stop.2
    exact ((at_diagonal p u.anchor u.abelian two pos t).mp l).symm ▸ w
  intro k x y z
  exact (r.classify u x y z).trans (renew_clock p u.anchor u.abelian two k x y z).symm

theorem renew_output (d : DualTests Q e f o) :
    SurveyInput Q (Renew Q e f o) e f o ∧ OrbitReturn Q (Renew Q e f o) e f o := by
  have p := d.1.geometry.spine
  have a := d.1.geometry.anchor
  have c : Abelian Q e f := (dilation_abelian p a).mp d.2
  obtain ⟨_,two⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin
    (show Radial Q e e from .inl rfl) (.inl rfl)
  obtain ⟨t,k,_⟩ := end_exists p a c two
  have w := (exhaustion_iff p a c t).mpr k.1
  have run : PositiveTrack Q e f o _ t := k.2
  have v := renew_clock p a c two w
  have g := survey_change (at_survey p a c two run) (fun x y z => (v x y z).symm)
  exact ⟨g,(renew_fixed g).mp (fun _ _ _ => Iff.rfl)⟩

theorem renew_datum (d : DualTests Q e f o) : Datum (Renew Q e f o) e f o :=
  complete_test_iff.mp ⟨Q,renew_output d⟩

theorem reapply_iff : Datum K e f o ↔
    SurveyInput (KernelEdges K) K e f o ∧ Agree K (Reapply K e f o) := by
  refine ⟨fun d => ⟨datum_input d,(renew_fixed (datum_input d)).mpr
    ((datum_input d).near.return_of_datum d)⟩,?_⟩
  rintro ⟨g,w⟩
  exact g.near.datum ((renew_fixed g).mp w)

#print axioms Renew
#print axioms Reapply
#print axioms renew_clock
#print axioms renew_fixed
#print axioms renew_output
#print axioms renew_datum
#print axioms reapply_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
