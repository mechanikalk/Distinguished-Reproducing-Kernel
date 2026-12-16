import NativePencilDecode

/-! Read conjunction and disjunction directly from the two recovered marks. -/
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

theorem draw_at_marks
    (one : ∀ a, TableOne L a ↔ a=e) (zero : ∀ b, TableCentre L b ↔ b=o)
    (C : (X → X → Prop) → X → X → X → X → X → Prop) :
    Agree (DrawRead L C) (C (Detected L) e o) := by
  intro x y z
  constructor
  · rintro ⟨a,b,u,v,h⟩
    obtain rfl := (one a).mp u
    obtain rfl := (zero b).mp v
    exact h
  exact fun h => ⟨e,o,(one e).mpr rfl,(zero o).mpr rfl,h⟩

/-- The conjunction is the product. Its sum with the disjunction is the input sum. -/
theorem drawn_truth_pair (p : Spine Q e f o) (hx : DrawBit Q e o x) (hy : DrawBit Q e o y)
    (m : Times Q e f x y a) (keep : ∀ s, Plus Q e f x y s → Plus Q e f a b s) (z : X) :
    (DrawBoth Q e o x y z ↔ z=a) ∧ (DrawEither Q e o x y z ↔ z=b) := by
  have mul (u : X) := (drawn_multiply p x y u).trans
    (p.incidence.projective_times p.moves x y u)
  have add (r s t : X) := (drawn_add p r s t).trans
    (p.incidence.projective_plus p.moves r s t)
  have ops := Seed.moves p.incidence p.moves
  refine ⟨⟨fun g => p.incidence.rays.single ((mul z).mp g.2.2) m,
    fun eq => ⟨hx,hy,(mul z).mpr (eq.symm ▸ m)⟩⟩,?_,?_⟩
  · rintro ⟨_,_,s,r,v,u,w⟩
    obtain rfl := p.incidence.rays.single ((mul r).mp u) m
    exact ops.cancel p.origin ((add _ _ _).mp w) (keep s ((add _ _ _).mp v))
  intro eq
  subst z
  obtain ⟨s,k⟩ := ops.sum_exists p.origin (product_axes m).1 (product_axes m).2
  exact ⟨hx,hy,s,a,(add _ _ _).mpr k,(mul _).mpr m,(add _ _ _).mpr (keep s k)⟩

theorem draw_truth_at (p : Spine (Detected L) e f o)
    (one : ∀ a, TableOne L a ↔ a=e) (zero : ∀ b, TableCentre L b ↔ b=o) (z : X) :
    ((DrawRead L DrawBoth o o z ↔ z=o) ∧ (DrawRead L DrawEither o o z ↔ z=o)) ∧
    ((DrawRead L DrawBoth o e z ↔ z=o) ∧ (DrawRead L DrawEither o e z ↔ z=e)) ∧
    ((DrawRead L DrawBoth e o z ↔ z=o) ∧ (DrawRead L DrawEither e o z ↔ z=e)) ∧
    ((DrawRead L DrawBoth e e z ↔ z=e) ∧ (DrawRead L DrawEither e e z ↔ z=e)) := by
  have ro : Radial (Detected L) e o := zero_axis p.origin
  have re : Radial (Detected L) e e := .inl rfl
  have bit (x : X) := (drawn_bit p x).trans (p.incidence.projective_times p.moves x x x)
  have bo := (bit o).mpr (p.times_zero_left ro)
  have be := (bit e).mpr (p.unit_left re)
  have row {x y a b : X} (u : DrawBit (Detected L) e o x) (v : DrawBit (Detected L) e o y)
      (m : Times (Detected L) e f x y a)
      (keep : ∀ s, Plus (Detected L) e f x y s → Plus (Detected L) e f a b s) :
      (DrawRead L DrawBoth x y z ↔ z=a) ∧ (DrawRead L DrawEither x y z ↔ z=b) :=
    let r := drawn_truth_pair p u v m keep z
    ⟨(draw_at_marks one zero DrawBoth x y z).trans r.1,
     (draw_at_marks one zero DrawEither x y z).trans r.2⟩
  exact ⟨row bo bo (p.times_zero_left ro) (fun _ => id),
    row bo be (p.times_zero_left re) (fun _ => id),
    row be bo (p.times_zero_right re) (fun _ => (Seed.moves p.incidence p.moves).commute p.origin),
    row be be (p.unit_left re) (fun _ => id)⟩

theorem draw_truth (d : DualTests Q e f o) (v : PencilMeasure Q e f o L) (z : X) :
    ((DrawRead L DrawBoth o o z ↔ z=o) ∧ (DrawRead L DrawEither o o z ↔ z=o)) ∧
    ((DrawRead L DrawBoth o e z ↔ z=o) ∧ (DrawRead L DrawEither o e z ↔ z=e)) ∧
    ((DrawRead L DrawBoth e o z ↔ z=o) ∧ (DrawRead L DrawEither e o z ↔ z=e)) ∧
    ((DrawRead L DrawBoth e e z ↔ z=e) ∧ (DrawRead L DrawEither e e z ↔ z=e)) :=
  draw_truth_at (pencil_reading d v) (pencil_detect d v).unit (pencil_detect d v).zero z

#print axioms draw_at_marks
#print axioms drawn_truth_pair
#print axioms draw_truth_at
#print axioms draw_truth
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
