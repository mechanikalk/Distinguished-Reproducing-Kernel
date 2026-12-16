import OrderedHeat

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Ordered
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw PolarThermal Release Temperature
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open RootCell

/-- Comparing the two products with a+b eliminates the common term
    ab. Either their common factor vanishes or it can be cancelled. -/
theorem ordered_heat_square_sign (p : Spine Q e f o) (comm : Abelian Q e f)
    (aa : Times Q e f a a x) (bb : Times Q e f b b y) :
    x=y ↔ a=b ∨ Plus Q e f a b o := by
  have op := Seed.moves p.incidence p.moves
  have ra := (product_axes aa).1
  have rb := (product_axes bb).1
  obtain ⟨_,ab⟩ := p.product ra rb
  constructor
  · rintro rfl
    obtain ⟨_,s⟩ := op.sum_exists p.origin ra rb
    rcases p.split s.1 with z|nz
    · exact .inr (p.pin z ▸ s)
    obtain ⟨_,u⟩ := p.product ra s.1
    obtain ⟨_,v⟩ := p.product rb s.1
    have eq := op.single p.origin (p.left_dist s aa ab u)
      (op.commute p.origin (p.left_dist s (comm ab) bb v))
    exact .inl (p.cancel_right nz (eq ▸ u) v)
  rintro (rfl|s)
  · exact p.incidence.rays.single aa bb
  exact op.cancel p.origin (op.commute p.origin (p.left_dist s aa ab (p.times_zero_right ra)))
    (p.left_dist s (comm ab) bb (p.times_zero_right rb))

/-- The two signs cannot both be norms away from the origin.
    This uses anisotropy alone and does not require a temperature. -/
theorem ordered_heat_disjoint (p : Spine Q e f o) (na : ¬ Origin Q a)
    (sa : SquareValue Q e f a) :
    ¬ ∃ b, Plus Q e f a b o ∧ SquareValue Q e f b := by
  rintro ⟨_,s,sb⟩
  exact norm_sum_live p sa sb na s p.origin

/-- If both square roots are represented by norms, they coincide
    even when their common square is zero. -/
theorem ordered_heat_root_unique (p : Spine Q e f o) (comm : Abelian Q e f)
    (sa : SquareValue Q e f a) (sb : SquareValue Q e f b)
    (aa : Times Q e f a a x) (bb : Times Q e f b b x) : a=b := by
  rcases (ordered_heat_square_sign p comm aa bb).mp rfl with eq|s
  · exact eq
  rcases p.split (product_axes aa).1 with z|nz
  · have op := Seed.moves p.incidence p.moves
    exact (p.pin z).trans (op.single p.origin s
      (op.commute p.origin (op.plus_zero (product_axes bb).1 z)))
  exact (ordered_heat_disjoint p nz sa ⟨_,s,sb⟩).elim

/-- The response separates into existence of a fixed root and
    representation of at least one sign of every fixed label. -/
theorem ordered_heat_signs (r : ReturnsAt K e f o) :
    (∀ x, ∃ w, Temperature.Response K e f x 3 2 w) ↔
    FixedRoots (Links K) e f ∧
      ∀ a, Adjoint (Links K) e f a a → SquareValue (Links K) e f a ∨
        ∃ b, Plus (Links K) e f a b o ∧ SquareValue (Links K) e f b := by
  obtain ⟨p,_,comm,_⟩ := geometry r
  constructor
  · intro heat
    have roots := ordered_heat_roots r (fun x _ => heat x)
    constructor
    · intro t st
      obtain ⟨a,sa,aa⟩ := roots t st
      exact ⟨a,norm_square_fixed p sa,aa⟩
    intro a fa
    obtain ⟨_,aa⟩ := p.product fa.1 fa.1
    obtain ⟨b,sb,bb⟩ := roots _ ⟨_,_,fa,aa⟩
    rcases (ordered_heat_square_sign p comm aa bb).mp rfl with eq|s
    · exact .inl (eq.symm ▸ sb)
    exact .inr ⟨b,s,sb⟩
  rintro ⟨roots,signs⟩
  apply ordered_heat_all r
  intro t st
  obtain ⟨a,fa,aa⟩ := roots t st
  rcases signs a fa with sa|⟨b,s,sb⟩
  · exact ⟨a,sa,aa⟩
  have rb := (norm_square_fixed p sb).1
  obtain ⟨_,bb⟩ := p.product rb rb
  have eq := (ordered_heat_square_sign p comm aa bb).mpr (.inr s)
  exact ⟨b,sb,eq.symm ▸ bb⟩

#print axioms ordered_heat_square_sign
#print axioms ordered_heat_disjoint
#print axioms ordered_heat_root_unique
#print axioms ordered_heat_signs
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Ordered
