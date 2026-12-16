import NativeRechartOpposite

/-! Two equal row factors remove the unit shift. Measuring one probe at the pivot and at x gives y and xy. This defines the product using only the return factors and radial incidence. -/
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
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

def FactorProbe (Q : X → X → Prop) (e f o x v z : X) :=
  Radial Q e z ∧ ∃ s, RowFactor Q e f o x v s ∧ RowFactor Q e f o z e s

def FactorTimes (Q : X → X → Prop) (e f o x y z : X) :=
  Radial Q e x ∧ ∃ v, FactorProbe Q e f o e v y ∧ FactorProbe Q e f o x v z

variable (h : ChartSample Q e f o)
include h

theorem factor_step (r : Radial Q e x) (z : X) :
    RowFactor Q e f o x e z ↔ Plus Q e f e x z := by
  have p := h.spine
  refine (row_factor p h.anchor x e z).trans ⟨?_,p.unit_form⟩
  rintro ⟨_,k,v⟩
  obtain rfl := pair_unique p k (p.unit_pair r)
  exact (p.incidence.projective_plus p.moves _ _ _).mp v

theorem factor_probe (x v z : X) :
    FactorProbe Q e f o x v z ↔ Projective.pairing Q e x v z := by
  have p := h.spine
  have m := Seed.moves p.incidence p.moves
  constructor
  · rintro ⟨r,_,l,k⟩
    obtain ⟨_,g,d⟩ := (row_factor p h.anchor _ _ _).mp l
    exact m.cancel p.origin ((p.incidence.projective_plus p.moves _ _ _).mp d)
      ((factor_step h r _).mp k) ▸ g
  intro g
  obtain ⟨_,a⟩ := m.sum_exists p.origin (.inl rfl) g.1
  exact ⟨g.1,_,(row_factor p h.anchor _ _ _).mpr
    ⟨_,g,(p.incidence.projective_plus p.moves _ _ _).mpr a⟩,(factor_step h g.1 _).mpr a⟩

theorem factor_times (x y z : X) :
    FactorTimes Q e f o x y z ↔ Times Q e f x y z := by
  have p := h.spine
  have eval {v b} (r : Radial Q e x) (g : Projective.pairing Q e e v y)
      (t : Times Q e f x y b) : Projective.pairing Q e x v b := by
    rcases p.split r with n|n
    · obtain rfl := p.pin n
      exact p.incidence.rays.single (p.times_zero_left g.1) t ▸ pair_zero_left p v
    obtain ⟨_,m,k,a⟩ := p.normalize r n
    exact pair_left p m k a a g t
  constructor
  · rintro ⟨r,v,g,k⟩
    obtain ⟨_,t⟩ := p.product r g.1
    exact pair_unique p (eval r ((factor_probe h _ _ _).mp g) t) ((factor_probe h _ _ _).mp k) ▸ t
  intro t
  obtain ⟨r,s⟩ := product_axes t
  obtain ⟨v,g⟩ := row_probe_value p p.unit s
  exact ⟨r,v,(factor_probe h _ _ _).mpr g,(factor_probe h _ _ _).mpr (eval r g t)⟩

#print axioms FactorProbe
#print axioms FactorTimes
#print axioms factor_step
#print axioms factor_probe
#print axioms factor_times
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
