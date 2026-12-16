import OrderedBase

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

/-- Taking the quotient preserves a root represented by an actual
    norm. The denominator is nonzero, while the numerator may vanish. -/
theorem ordered_heat_ratio (p : Spine Q e f o) (ab : Abelian Q e f)
    (wk : Times Q e f w k d) (nk : ¬ Origin Q k)
    (su : SquareValue Q e f u) (uu : Times Q e f u u d)
    (sv : SquareValue Q e f v) (vv : Times Q e f v v k) :
    ∃ b, SquareValue Q e f b ∧ Times Q e f b b w := by
  have ru := (product_axes uu).1
  have rv := (product_axes vv).1
  have nv : ¬ Origin Q v := Temperature.live_right p vv nk
  obtain ⟨i,ri,_,vi,_⟩ := p.two_sided_inverse rv nv
  have si := square_inverse p (unit_central ab) sv vi
  obtain ⟨b,ui⟩ := p.product ru ri
  have sb := square_product p (unit_central ab) su si ui
  have bv := p.associate ui (ab vi) (p.unit_right ru)
  obtain ⟨_,bb⟩ := p.product (product_axis ui) (product_axis ui)
  have eq := p.cancel_right nk (product_rectangle p ab bb vv bv bv uu) wk
  exact ⟨b,sb,eq ▸ bb⟩

/-- Remove one cube, retaining norm representation of the root. -/
theorem ordered_heat_cube (p : Spine Q e f o) (ab : Abelian Q e f)
    (sa : SquareValue Q e f a) (na : ¬ Origin Q a)
    (aa : Times Q e f a a b) (cu : Times Q e f b a d)
    (st : SquareValue Q e f t) (tt : Times Q e f t t d) :
    ∃ u, SquareValue Q e f u ∧ Times Q e f u u a :=
  ordered_heat_ratio p ab (ab cu) (p.product_nonzero na na aa) st tt sa aa

/-- If 1+t always has a represented root, the shifted pair
    1+t and 1+t⁻¹ supplies a represented root of t. -/
theorem ordered_heat_unshift (p : Spine Q e f o) (ab : Abelian Q e f)
    (shift : ∀ t a, SquareValue Q e f t → Plus Q e f e t a →
      ∃ b, SquareValue Q e f b ∧ Times Q e f b b a) :
    ∀ t, SquareValue Q e f t → ∃ b, SquareValue Q e f b ∧ Times Q e f b b t := by
  intro t st
  have op := Seed.moves p.incidence p.moves
  have rt := (norm_square_fixed p st).1
  rcases p.split rt with z|nz
  · obtain rfl := p.pin z
    exact ⟨_,st,p.times_zero_left rt⟩
  obtain ⟨u,ru,_,tu,_⟩ := p.two_sided_inverse rt nz
  have su := square_inverse p (unit_central ab) st tu
  obtain ⟨k,ek⟩ := op.sum_exists p.origin (a:=e) (.inl rfl) ru
  obtain ⟨d,tk⟩ := p.product rt ek.1
  have ed := op.commute p.origin (p.left_dist ek (p.unit_right rt) tu tk)
  obtain ⟨_,sa,aa⟩ := shift t d st ed
  obtain ⟨_,sb,bb⟩ := shift u k su ek
  exact ordered_heat_ratio p ab tk (norm_sum_live p (unit_square p) su p.unit ek) sa aa sb bb

#print axioms ordered_heat_ratio
#print axioms ordered_heat_cube
#print axioms ordered_heat_unshift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Ordered
