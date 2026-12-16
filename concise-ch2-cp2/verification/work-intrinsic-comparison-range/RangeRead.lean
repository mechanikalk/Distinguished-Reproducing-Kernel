import RangeRows
import RangeAxis
import RangeOrder
import RangeSpread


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

variable {S T : X → Prop} {q g i' j' : X} {n : Nat}

/-- The five entries read the order of the two compact diagonals. -/
theorem precedes_iff (law : ReturnsAt K e f o) (kx : K x x a) (ky : K y y b) :
    Precedes K x y ↔ NormBelow (Links K) e f a b := by
  obtain ⟨p,anc,ab,_⟩ := geometry law
  constructor
  · rintro ⟨a',b',u,v,kx',ky',ku,kv,uv⟩
    have one := datum_functional law.datum
    obtain rfl := one _ _ _ _ kx kx'
    obtain rfl := one _ _ _ _ ky ky'
    obtain ⟨sa,_,na⟩ := diagonal law kx
    have ra := (norm_square_fixed p sa).1
    have rb := (norm_square_fixed p (diagonal law ky).1).1
    obtain ⟨r,aa⟩ := p.product ra ra
    obtain ⟨m,mul⟩ := p.product ra rb
    exact (norm_mul_iff p (unit_central ab) sa na aa mul).mp
      (gram_table law ku kv uv (pair_square p sa aa) mul)
  intro le
  obtain ⟨_,_,xx,_⟩ := pair_value p x x
  obtain ⟨_,_,yy,_⟩ := pair_value p y y
  exact realize law xx yy ((diagonal_order law xx yy kx ky).mp le)

theorem radius_iff (law : ReturnsAt K e f o) (xx : Projective.pairing (Links K) e x x u)
    (yy : Projective.pairing (Links K) e y y v) :
    Precedes K x y ↔ NormBelow (Links K) e f u v := by
  obtain ⟨_,_,kx,_⟩ := Release.rises law x
  obtain ⟨_,_,ky,_⟩ := Release.rises law y
  exact (precedes_iff law kx ky).trans (diagonal_order law xx yy kx ky)

theorem cone_iff (law : ReturnsAt K e f o) (sx : SquareValue (Links K) e f x)
    (sy : SquareValue (Links K) e f y) :
    Precedes K x y ↔ NormBelow (Links K) e f x y := by
  obtain ⟨p,anc,ab,_⟩ := geometry law
  have rx := (norm_square_fixed p sx).1
  have ry := (norm_square_fixed p sy).1
  obtain ⟨_,xx⟩ := p.product rx rx
  obtain ⟨_,yy⟩ := p.product ry ry
  exact (radius_iff law (pair_square p sx xx) (pair_square p sy yy)).trans
    (sq_order p anc ab sx sy xx yy)

theorem reflexive (law : ReturnsAt K e f o) (x : X) : Precedes K x x := by
  obtain ⟨a,_,kx,_⟩ := Release.rises law x
  exact ⟨a,a,x,x,kx,kx,kx,kx,kx⟩

theorem chain (law : ReturnsAt K e f o) (xy : Precedes K x y) (yz : Precedes K y z) :
    Precedes K x z := by
  obtain ⟨p,anc,_⟩ := geometry law
  obtain ⟨_,_,kx,_⟩ := Release.rises law x
  obtain ⟨_,_,ky,_⟩ := Release.rises law y
  obtain ⟨_,_,kz,_⟩ := Release.rises law z
  exact (precedes_iff law kx kz).mpr
    (norm_trans p anc ((precedes_iff law kx ky).mp xy) ((precedes_iff law ky kz).mp yz))

theorem same_radius (law : ReturnsAt K e f o) (kx : K x x a) (ky : K y y b) :
    (Precedes K x y ∧ Precedes K y x) ↔ a=b := by
  have p := (geometry law).1
  constructor
  · exact fun h => norm_antisymm p ((precedes_iff law kx ky).mp h.1)
      ((precedes_iff law ky kx).mp h.2)
  intro eq
  subst b
  exact ⟨⟨a,a,x,x,kx,ky,kx,kx,kx⟩,⟨a,a,x,x,ky,kx,kx,kx,kx⟩⟩

/-- The least class consists exactly of origins. Reading any such point
    against itself recovers the same unit, without supplying a chart. -/
theorem least (law : ReturnsAt K e f o) :
    (∀ y, Precedes K x y) ↔ Origin (Links K) x := by
  obtain ⟨p,_,_,_⟩ := geometry law
  obtain ⟨a,_,kx,_⟩ := Release.rises law x
  constructor
  · intro all
    have ae := (precedes_iff law kx (law.1.1 o)).mp (all o)
    exact (ball_compact_unit law kx).mp (norm_antisymm p ae (diagonal law kx).2.1)
  intro hx y
  obtain ⟨_,_,ky,_⟩ := Release.rises law y
  exact (precedes_iff law ((ball_compact_unit law kx).mpr hx ▸ kx : K x x e) ky).mpr
    (diagonal law ky).2.1

theorem read_unit (law : ReturnsAt K e f o) :
    (∃ x, (∀ y, Precedes K x y) ∧ K x x m) ↔ m=e := by
  constructor
  · rintro ⟨x,low,row⟩
    exact (ball_compact_unit law row).mpr ((least law).mp low)
  intro eq
  subst m
  exact ⟨o,(least law).mpr (geometry law).1.origin,law.1.1 o⟩

theorem inflation (law : ReturnsAt K e f o) (kx : K x x a) :
    Precedes K x a ∧ ¬ Precedes K a x := by
  obtain ⟨p,anc,_⟩ := geometry law
  obtain ⟨_,_,k,ka,_,_,lt⟩ := Release.rises law x
  obtain rfl := datum_functional law.datum _ _ _ _ kx k
  have le := (norm_test p anc _ _).mp lt.1
  exact ⟨(precedes_iff law kx ka).mpr le,
    fun rev => lt.2 (norm_antisymm p le ((precedes_iff law ka kx).mp rev))⟩

theorem reflects (law : ReturnsAt K e f o) (kx : K x x a) (ky : K y y b) :
    Precedes K a b ↔ Precedes K x y :=
  (cone_iff law (diagonal law kx).1 (diagonal law ky).1).trans (precedes_iff law kx ky).symm

#print axioms precedes_iff
#print axioms radius_iff
#print axioms cone_iff
#print axioms reflexive
#print axioms chain
#print axioms same_radius
#print axioms least
#print axioms read_unit
#print axioms inflation
#print axioms reflects
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range
