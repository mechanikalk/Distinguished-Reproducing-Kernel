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

/-- Multiplying a pair of ordered powers by the ordered bases preserves
    their order even on a partial norm cone. -/
theorem power_monotone (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (su : SquareValue Q e f u) (sv : SquareValue Q e f v)
    (hu : Power Q e f u i a) (hv : Power Q e f v i b)
    (le : NormBelow Q e f u v) : NormBelow Q e f a b := by
  induction i generalizing a b with
  | zero =>
    obtain ⟨_,rfl⟩ := hu
    obtain ⟨_,rfl⟩ := hv
    exact norm_refl p (.inl rfl)
  | succ i ih =>
    obtain ⟨c,hc,cu⟩ := hu
    obtain ⟨d,hd,dv⟩ := hv
    exact cone_products p anc ab (rational_nonnegative p ab su hc) sv (ih hc hd) le cu dv

/-- On positive powers the preceding comparison is an equivalence
    whenever the upper base is nonzero. -/
theorem power_order (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (su : SquareValue Q e f u) (sv : SquareValue Q e f v) (nv : ¬ Origin Q v)
    (hi : 1 ≤ i) (hu : Power Q e f u i a) (hv : Power Q e f v i b) :
    NormBelow Q e f a b ↔ NormBelow Q e f u v :=
  ⟨power_order_reflect p anc ab su sv nv hi hu hv, power_monotone p anc ab su sv hu hv⟩

/-- For two products equal to one, multiplication by the common
    cross term translates the response order to the diagonal order. -/
theorem reciprocal_order (p : Spine Q e f o) (ab : Abelian Q e f)
    (sa : SquareValue Q e f a) (sv : SquareValue Q e f v)
    (au : Times Q e f a u e) (bv : Times Q e f b v e) :
    NormBelow Q e f v u ↔ NormBelow Q e f a b := by
  obtain ⟨_,av⟩ := p.product (product_axes au).1 (product_axes bv).2
  have na := live_right p (ab au) p.unit
  have nv := live_right p bv p.unit
  exact (norm_mul_iff p (unit_central ab) sa na av au).symm.trans
    (norm_mul_iff p (unit_central ab) sv nv (ab av) (ab bv))

/-- At any common positive represented temperature, the intrinsic order
    of points is exactly the reverse order of their relative responses. -/
theorem reversed (law : ReturnsAt K e f o) (hi : 1 ≤ i) (hj : 1 ≤ j)
    (rx : Temperature.Response K e f x i j u) (ry : Temperature.Response K e f y i j v) :
    NormBelow (Links K) e f v u ↔ Precedes K x y := by
  obtain ⟨p,anc,ab,_⟩ := Release.geometry law
  have nu := responsive law hj rx
  obtain ⟨su,a,c,r,kx,ha,hu,cr⟩ := rx
  obtain ⟨sv,b,d,s,ky,hb,hv,ds⟩ := ry
  have sa := (Temperature.diagonal law kx).1
  obtain ⟨sb,_,nb⟩ := Temperature.diagonal law ky
  have sc := rational_nonnegative p ab sa ha
  have ss := rational_nonnegative p ab sv hv
  exact (power_order p anc ab sv su nu hj hv hu).symm.trans
    ((reciprocal_order p ab sc ss cr ds).trans
      ((power_order p anc ab sa sb nb hi ha hb).trans (precedes_iff law kx ky).symm))

#print axioms power_monotone
#print axioms power_order
#print axioms reciprocal_order
#print axioms reversed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range
