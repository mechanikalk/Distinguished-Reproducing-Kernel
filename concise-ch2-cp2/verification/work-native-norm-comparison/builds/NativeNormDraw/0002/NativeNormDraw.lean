import NativeNormCompact

/-! The compact reading from the centre gives the ratio q/t without a
division convention. Testing n·t = q recovers exactly the represented
norms, so the same unmarked table also tests for a represented gap. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times)

variable {X : Type} {Q : X → X → Prop} {L : X → X → X → Prop} {e f o : X}

def DrawNorm (L : X → X → X → Prop) (n : X) :=
  ∃ o x q t, TableCentre L o ∧ TableMetric L true o x q t ∧ DrawRead L DrawMultiply n t q

def DrawBelow (L : X → X → X → Prop) (x y : X) :=
  ∃ n, DrawNorm L n ∧ DrawRead L DrawAdd x n y

theorem norm_draw (d : DualTests Q e f o) (v : PencilMeasure Q e f o L) (n : X) :
    DrawNorm L n ↔ SquareValue Q e f n := by
  have p := d.1.geometry.spine
  have a := d.1.geometry.anchor
  have c : Abelian Q e f := (dilation_abelian p a).mp d.2
  have cent : NormsCentral Q e f := unit_central c
  have marks := pencil_detect d v
  have mul (t q : X) := ((matches_drawings d v).mul n t q).trans
    ((measured_iff.mpr d).arithmetic.times n t q)
  constructor
  · rintro ⟨z,x,q,t,hz,⟨b,hb,h⟩,nt⟩
    obtain rfl := (marks.zero z).mp hz
    obtain rfl := (marks.unit b).mp hb
    have metric := (marks.contact.metric _ true _ x q t).mp h
    obtain ⟨_,_,xx,_⟩ := pair_value p x x
    obtain ⟨st,live,_⟩ := compact_ratio p a cent xx metric
    exact square_remove p cent st live (c ((mul t q).mp nt)) (norm_compact p a c metric).1
  intro sq
  obtain ⟨x,xx,_⟩ := perpendicular_square p a e sq
  obtain ⟨q,t,h,_⟩ := (signed_domains p a o x).1
  exact ⟨o,x,q,t,(marks.zero o).mpr rfl,
    ⟨e,(marks.unit e).mpr rfl,(marks.contact.metric e true o x q t).mpr h⟩,
    (mul t q).mpr (compact_ratio p a cent xx h).2.2⟩

theorem norm_draw_below (d : DualTests Q e f o) (v : PencilMeasure Q e f o L) (x y : X) :
    DrawBelow L x y ↔ NormTest Q e x y := by
  apply Iff.trans _ (norm_test d.1.geometry.spine d.1.geometry.anchor x y).symm
  exact exists_congr fun n => and_congr (norm_draw d v n)
    (((matches_drawings d v).add x n y).trans ((measured_iff.mpr d).arithmetic.plus x n y))

#print axioms DrawNorm
#print axioms DrawBelow
#print axioms norm_draw
#print axioms norm_draw_below
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
