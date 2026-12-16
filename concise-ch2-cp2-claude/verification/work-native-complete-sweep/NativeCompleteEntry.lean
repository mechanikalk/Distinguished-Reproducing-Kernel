import NativeCompleteInput

/-! Matching probes determine one axial point. Sliding the origin to the unit shifts that point by the unit. -/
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


def ShiftEntry (Q : X → X → Prop) (e f o x y b : X) :=
  ∃ a M, Radial Q e a ∧ SameProbes Q x y a e ∧ Slide Q f M ∧ M o e ∧ M a b

theorem shift_entry (p : Spine Q e f o) (x y b : X) :
    ShiftEntry Q e f o x y b ↔ Projective.form Q e true x y b := by
  have add := p.incidence.projective_plus p.moves
  constructor
  · rintro ⟨a,M,ra,same,m,me,mb⟩
    obtain ⟨_,_,pair,_⟩ := pair_value p x y
    obtain rfl := (probe_equal p pair (p.unit_pair ra)).mp same
    exact ⟨_,pair,(add _ _ _).mpr (shifted_increment p (slide_relation m) me ra mb)⟩
  rintro ⟨a,pair,sum⟩
  obtain ⟨M,m,me⟩ := p.axis_slide (show Radial Q e e from .inl rfl)
  obtain ⟨_,mb⟩ := m.total a
  have step := shifted_increment p (slide_relation m) me pair.1 mb
  exact ⟨a,M,pair.1,(probe_equal p pair (p.unit_pair pair.1)).mpr rfl,m,me,
    p.incidence.single p.moves step ((add _ _ _).mp sum) ▸ mb⟩

theorem entry_total (p : Spine Q e f o) (x y : X) : ∃ b, ShiftEntry Q e f o x y b := by
  obtain ⟨a,ra,pair,_⟩ := pair_value p x y
  obtain ⟨M,m,me⟩ := p.axis_slide (show Radial Q e e from .inl rfl)
  obtain ⟨b,mb⟩ := m.total a
  exact ⟨b,a,M,ra,(probe_equal p pair (p.unit_pair ra)).mpr rfl,m,me,mb⟩

theorem entry_unique (p : Spine Q e f o) (g : ShiftEntry Q e f o x y b)
    (k : ShiftEntry Q e f o x y c) : b=c := by
  obtain ⟨_,_,r,s,m,me,mb⟩ := g
  obtain ⟨_,_,v,w,n,ne,nc⟩ := k
  obtain ⟨_,_,pair,_⟩ := pair_value p x y
  obtain rfl := (probe_equal p pair (p.unit_pair r)).mp s
  obtain rfl := (probe_equal p pair (p.unit_pair v)).mp w
  exact p.incidence.single p.moves (shifted_increment p (slide_relation m) me r mb)
    (shifted_increment p (slide_relation n) ne v nc)

#print axioms ShiftEntry
#print axioms shift_entry
#print axioms entry_total
#print axioms entry_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
