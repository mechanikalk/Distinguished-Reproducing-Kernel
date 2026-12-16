import NativePairedBook

/-! A polar contact with the unit locus characterizes the closed exterior.
The construction projects toward the given point and fills the perpendicular
with a represented square. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Plus Times)

variable {X : Type} {Q : X → X → Prop}
variable {e f o x y n r : X}

def Beyond (Q : X → X → Prop) (x : X) :=
  ∃ y, ContactUnit Q y ∧ OppositeContact Q x y

theorem exterior_unit_flip (p : Spine Q e f o) (xy : Projective.pairing Q e x y e) :
    Projective.pairing Q e y x e := by
  obtain ⟨_,_,yx,_⟩ := pair_value p y x
  exact adjoint_unique p (pair_hermitian p xy yx) (adjoint_unit p) ▸ yx

theorem exterior_gap (p : Spine Q e f o) (a : Anchor Q e)
    (h : Beyond Q x) (xx : Projective.pairing Q e x x n) :
    ∃ r, SquareValue Q e f r ∧ Plus Q e f e r n := by
  obtain ⟨y,u,k⟩ := h
  have yy := (pole_pair p a y).mp u
  have xy := (pole_cross p a x y).mp k
  have one := p.unit_left (.inl rfl)
  exact gap_project p a xx yy xy (exterior_unit_flip p xy) one one

theorem exterior_live (p : Spine Q e f o) (sq : SquareValue Q e f r)
    (sum : Plus Q e f e r n) : ¬ Origin Q n := by
  obtain ⟨_,_,d,m⟩ := sq
  exact fun z => p.unit (anisotropic p (adjoint_unit p) d (p.unit_left (.inl rfl)) m sum z).1

theorem exterior_contact (p : Spine Q e f o) (a : Anchor Q e) (c : Abelian Q e f)
    (xx : Projective.pairing Q e x x n) (sq : SquareValue Q e f r)
    (sum : Plus Q e f e r n) : Beyond Q x := by
  have ops := Seed.moves p.incidence p.moves
  have central : NormsCentral Q e f := fun {_ _ _ _ _} _ _ _ m => c m
  obtain ⟨k,rk,_,nk,kn,_⟩ := p.two_sided_inverse xx.1 (exterior_live p sq sum)
  have sk := square_inverse p central (diagonal_square p a xx) nk
  obtain ⟨b,prod⟩ := p.product ((p.incidence.projective_plus p.moves _ _ _).mpr sum).2.1 rk
  have split := p.right_dist sum (p.unit_left rk) prod nk
  obtain ⟨z,sc⟩ := scale_full p rk x
  have xz := exterior_unit_flip p (scale_pairing_left p sc xx kn)
  have zz := scale_pairing_left p sc xz (p.unit_right rk)
  obtain ⟨w,ww,xw⟩ := perpendicular_square p a x (square_product p central sq sk prod)
  have zw := scale_pairing_left p sc xw (p.times_zero_right rk)
  obtain ⟨y,s⟩ := sum_full p z w
  have zy := add_second p s zz zw (ops.plus_zero rk p.origin)
  have wy := add_second p s (square_zero_flip p zw) ww
    (ops.commute p.origin (ops.plus_zero ww.1 p.origin))
  have yy := add_first p s zy wy split
  have xy := add_second p s xz xw (ops.plus_zero xz.1 p.origin)
  exact ⟨y,(pole_pair p a y).mpr yy,(pole_cross p a x y).mpr xy⟩

theorem beyond_iff (p : Spine Q e f o) (a : Anchor Q e) (c : Abelian Q e f) (x : X) :
    Beyond Q x ↔ ∃ n r, Projective.pairing Q e x x n ∧ SquareValue Q e f r ∧ Plus Q e f e r n := by
  constructor
  · intro h
    obtain ⟨n,_,xx,_⟩ := pair_value p x x
    obtain ⟨r,sq,sum⟩ := exterior_gap p a h xx
    exact ⟨n,r,xx,sq,sum⟩
  rintro ⟨_,_,xx,sq,sum⟩
  exact exterior_contact p a c xx sq sum

#print axioms Beyond
#print axioms exterior_unit_flip
#print axioms exterior_gap
#print axioms exterior_live
#print axioms exterior_contact
#print axioms beyond_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
