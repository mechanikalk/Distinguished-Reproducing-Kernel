import RangeCube
import RangeQuadrance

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

theorem returned_form (law : ReturnsAt K e f o) (kz : K x y z)
    (form : Projective.form (Links K) e true x y c) : Cube (Links K) e c z := by
  obtain ⟨p,_,_,ag⟩ := Release.geometry law
  obtain ⟨v,fv,cz⟩ := (ag x y z).mp kz
  obtain ⟨_,_,_,only⟩ := form_value p true x y
  have eq := (only v fv).trans (only c form).symm
  subst v
  exact cz

/-- On the axis the diagonal pairing of z is z times its adjoint.
    Here z can be any returned value, including a mixed comparison. -/
theorem returned_norm (law : ReturnsAt K e f o) (kz : K x y z)
    (nz : Projective.pairing (Links K) e z z r) :
    ∃ w, Adjoint (Links K) e f z w ∧ Times (Links K) e f z w r := by
  obtain ⟨p,anc,ab,ag⟩ := Release.geometry law
  obtain ⟨_,rz,_,only⟩ := Polar.dual_value p anc ab true x y
  obtain rfl := only z ((ag _ _ _).mp kz)
  obtain ⟨w,adj⟩ := adjoint_exists p rz
  obtain ⟨u,zw⟩ := p.product rz adj.1
  exact ⟨w,adj,pair_unique p (line_pair p rz adj zw) nz ▸ zw⟩

/-- For any two points, |K(x,y)|² = spread(x,y)³ K(x,x) K(y,y). -/
theorem spread_cube {q : X} (law : ReturnsAt K e f o)
    (kx : K x x a) (ky : K y y b) (kz : K x y z)
    (meas : Projective.metric (Links K) e true x y q t)
    (nz : Projective.pairing (Links K) e z z r) (mul : Times (Links K) e f a b m) :
    ∃ l, Cube (Links K) e t l ∧ Times (Links K) e f l m r := by
  obtain ⟨p,_,ab,_⟩ := Release.geometry law
  obtain ⟨_,_,_,_,_,_,xx,yy,xy,adj,cd,prod,scale⟩ := gram_metric law meas
  have cm := cube_pair p ab (returned_form law kx xx) (returned_form law ky yy) prod mul
  obtain ⟨_,az,zw⟩ := returned_norm law kz nz
  have cr := cube_magnitude p ab (returned_form law kz xy) adj cd az zw
  have rt := (product_axes scale).1
  obtain ⟨s,tt⟩ := p.product rt rt
  obtain ⟨l,st⟩ := p.product (product_axis tt) rt
  have conv := p.incidence.projective_times p.moves
  have ct : Cube (Links K) e t l := ⟨s,(conv _ _ _).mpr tt,(conv _ _ _).mpr st⟩
  exact ⟨l,ct,cube_product p ab scale ct cm cr⟩

theorem gram_table (law : ReturnsAt K e f o)
    (kx : K x x a) (ky : K y y b) (kz : K x y z)
    (nz : Projective.pairing (Links K) e z z r) (mul : Times (Links K) e f a b m) :
    NormBelow (Links K) e f r m := by
  obtain ⟨p,anc,ab,_⟩ := Release.geometry law
  obtain ⟨q,t,meas,_⟩ := (signed_domains p anc x y).1
  obtain ⟨l,ct,lm⟩ := spread_cube law kx ky kz meas nz mul
  obtain ⟨sq,st,add⟩ := gram_readings law meas
  have ee := (p.incidence.projective_times p.moves e e e).mpr (p.unit_left (.inl rfl))
  have le := cube_monotone p anc ab st (unit_square p) ⟨q,sq,add⟩ ct ⟨e,ee,ee⟩
  have sm := square_product p (unit_central ab) (Temperature.diagonal law kx).1
    (Temperature.diagonal law ky).1 mul
  exact norm_mul p (unit_central ab) sm (ab lm) (p.unit_right (product_axis mul)) le

#print axioms returned_form
#print axioms returned_norm
#print axioms spread_cube
#print axioms gram_table
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range
