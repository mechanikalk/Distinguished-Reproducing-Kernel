import NativeOrbitReturnEntry

/-! The two marked points exhaust the strip bits. Their products and the
remainders of their sums give all four rows of the two operations. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times Corner Grid)
open PencilMoves (zero_axis)

variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i x y q s t u v a b r z w k n j l d : X}
variable {M N D T S : X → X → Prop}

open NativeIncidencePlane (Bit)

def StripTruth (Q : X → X → Prop) (e f o : X) :=
  o ≠ e ∧ (∀ x, StripBit Q e f x ↔ x=o ∨ x=e) ∧
  ∀ z, ((StripBoth Q e f o o z ↔ z=o) ∧ (StripEither Q e f o o z ↔ z=o)) ∧
    ((StripBoth Q e f o e z ↔ z=o) ∧ (StripEither Q e f o e z ↔ z=e)) ∧
    ((StripBoth Q e f e o z ↔ z=o) ∧ (StripEither Q e f e o z ↔ z=e)) ∧
    ((StripBoth Q e f e e z ↔ z=e) ∧ (StripEither Q e f e e z ↔ z=e))

theorem strip_truth (p : Spine Q e f o) (h : ShearArithmetic Q e f) : StripTruth Q e f o := by
  refine ⟨fun eq => p.unit (eq ▸ p.origin),fun x => (h.bit x).trans
    (or_congr ⟨p.pin,fun eq => eq.symm ▸ p.origin⟩ Iff.rfl),?_⟩
  intro z
  have ops := Seed.moves p.incidence p.moves
  have row {x y a b : X} (hx : Bit Q e x) (hy : Bit Q e y)
      (m : Times Q e f x y a) (keep : ∀ s, Plus Q e f x y s → Plus Q e f a b s) :
      (StripBoth Q e f x y z ↔ z=a) ∧ (StripEither Q e f x y z ↔ z=b) := by
    refine ⟨(h.both x y z).trans ⟨fun g => p.incidence.rays.single g.2.2 m,
      fun eq => ⟨hx,hy,eq.symm ▸ m⟩⟩,(h.either x y z).trans ⟨?_,?_⟩⟩
    · rintro ⟨_,_,s,r,v,u,w⟩
      obtain rfl := p.incidence.rays.single u m
      exact ops.cancel p.origin w (keep s v)
    intro eq
    subst z
    obtain ⟨s,k⟩ := ops.sum_exists p.origin (product_axes m).1 (product_axes m).2
    exact ⟨hx,hy,s,a,k,m,keep s k⟩
  have ro : Radial Q e o := zero_axis p.origin
  have re : Radial Q e e := .inl rfl
  have bo : Bit Q e o := .inl p.origin
  have be : Bit Q e e := .inr rfl
  exact ⟨row bo bo (p.times_zero_left ro) (fun _ => id),
    row bo be (p.times_zero_left re) (fun _ => id),
    row be bo (p.times_zero_right re) (fun _ => ops.commute p.origin),
    row be be (p.unit_left re) (fun _ => id)⟩

#print axioms StripTruth
#print axioms strip_truth
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
