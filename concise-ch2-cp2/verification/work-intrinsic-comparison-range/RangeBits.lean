import RangeRead

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Plus Times)
open PencilMoves (product_axis zero_axis)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)

variable {X : Type} {Q : X → X → Prop} {K L : X → X → X → Prop}
variable {e f o x y z a b c d r s t u v m w : X}

open Growth Release Temperature

open NativeIncidencePlane (Power Numeral)
variable {i j : Nat} {h k l : X}

/-- Both bit labels and only these labels occur at the first extension. -/
theorem first_bits (law : ReturnsAt K e f o) : AtBit K x ↔ Growth.Stage K 1 x := by
  have p := (Release.geometry law).1
  change AtBit K x ↔ Growth.Step K (Origin (Links K)) x
  constructor
  · rintro (hx|⟨y,hy,out⟩)
    · exact .inl hx
    exact .inr ⟨y,y,hy,hy,out⟩
  rintro (hx|⟨a,b,ha,hb,out⟩)
  · exact .inl hx
  obtain rfl := (p.pin ha).trans (p.pin hb).symm
  exact .inr ⟨a,ha,out⟩

/-- Recording a verified proposition uses only a first-stage bit. -/
theorem early_bit (law : ReturnsAt K e f o) (P : Prop) :
    (∃ x, Growth.Stage K 1 x ∧ ReadsBit K P x ∧ AtUnit K x) ↔ P := by
  constructor
  · rintro ⟨_,_,read,unit⟩
    exact read.2.mpr unit
  intro hp
  obtain ⟨x,read,unit⟩ := (law.source.verified P).mpr hp
  exact ⟨x,(first_bits law).mp read.1,read,unit⟩

/-- Recording either truth value requires a decision for this proposition. -/
theorem early_read (law : ReturnsAt K e f o) (P : Prop) :
    (∃ x, Growth.Stage K 1 x ∧ ReadsBit K P x) ↔ P ∨ ¬ P := by
  constructor
  · rintro ⟨x,_,read⟩
    exact (law.source.readable P).mp ⟨x,read⟩
  intro dec
  obtain ⟨x,read⟩ := (law.source.readable P).mpr dec
  exact ⟨x,(first_bits law).mp read.1,read⟩

theorem closed_bits (law : ReturnsAt K e f o) (S : X → Prop) (inh : ∃ x, S x)
    (down : ∀ x y, S y → Precedes K x y → S x)
    (diag : ∀ x d, S x → K x x d → S d) (bit : AtBit K x) : S x := by
  obtain ⟨y,sy⟩ := inh
  have keep (z : X) (hz : Origin (Links K) z) : S z :=
    down z y sy ((least law).mpr hz y)
  rcases bit with hx|⟨z,hz,kz⟩
  · exact keep x hx
  exact diag z x (keep z hz) kz

theorem bit_closed (law : ReturnsAt K e f o) (P : Prop) (S : X → Prop) (inh : ∃ x, S x)
    (down : ∀ x y, S y → Precedes K x y → S x)
    (diag : ∀ x d, S x → K x x d → S d) :
    (∃ x, S x ∧ ReadsBit K P x ∧ AtUnit K x) ↔ P := by
  constructor
  · rintro ⟨_,_,read,unit⟩
    exact read.2.mpr unit
  intro hp
  obtain ⟨x,read,unit⟩ := (law.source.verified P).mpr hp
  exact ⟨x,closed_bits law S inh down diag read.1,read,unit⟩

#print axioms first_bits
#print axioms early_bit
#print axioms early_read
#print axioms closed_bits
#print axioms bit_closed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range
