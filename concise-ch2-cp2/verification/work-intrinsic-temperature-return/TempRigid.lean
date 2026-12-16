import TempFreeze


set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Temperature
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Plus Times)
open PencilMoves (product_axis zero_axis)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)

variable {X : Type} {Q : X → X → Prop} {K L : X → X → X → Prop}
variable {e f o x y z a b c d r s t u v m w : X}

open Growth Release

open NativeIncidencePlane (Power)
variable {i j : Nat} {h k l : X}

/-- At the first new point the compact diagonal is eight, constructed
    here as three doublings from the unit. -/
theorem first (law : ReturnsAt K e f o) :
    ∃ t u d, Plus (Links K) e f e e t ∧ Plus (Links K) e f t t u ∧
      Plus (Links K) e f u u d ∧ K o o e ∧ K e e d ∧
      (∀ n w, Weight K e f e n w ↔ ∃ v, Power (Links K) e f d n v ∧ Times (Links K) e f v w e) := by
  obtain ⟨p,_,_,ag⟩ := geometry law
  have re : Radial (Links K) e e := .inl rfl
  obtain ⟨t,two⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin re re
  obtain ⟨u,tt⟩ := p.product two.1 two.1
  obtain ⟨d,ut⟩ := p.product (product_axis tt) two.1
  have four := p.left_dist two (p.unit_right two.1) (p.unit_right two.1) tt
  have eight := p.left_dist two (p.unit_right four.1) (p.unit_right four.1) ut
  have row := (ag _ _ _).mpr
    (Growth.evaluate p (depth_unit p) (depth_unit p) (p.unit_right re) two tt ut).1
  refine ⟨t,u,d,two,four,eight,law.1.1 o,row,?_⟩
  intro n w
  constructor
  · rintro ⟨_,_,out,pow,inv⟩
    obtain rfl := datum_functional law.datum _ _ _ _ out row
    exact ⟨_,pow,inv⟩
  rintro ⟨_,pow,inv⟩
  exact ⟨d,_,row,pow,inv⟩

theorem strict_power (law : ReturnsAt K e f o) (row : K x x d)
    (nx : ¬ Origin (Links K) x) (lt : i < j) (pa : Power (Links K) e f d i a)
    (pb : Power (Links K) e f d j b) : NormLess (Links K) e a b := by
  obtain ⟨p,anc,ab,_⟩ := geometry law
  obtain ⟨sd,ed,_⟩ := diagonal law row
  obtain ⟨sa,ea⟩ := at_power law row pa
  obtain ⟨t,⟨u,pu,ud⟩,tb⟩ := rational_prefix p anc ab sd ed (show i+1 ≤ j from lt) pb
  obtain ⟨_,_,_,only⟩ := powers p (product_axes ud).2 i
  have ua := (only u pu).trans (only a pa).symm
  subst u
  have ae := p.unit_right (product_axes ud).1
  have le := norm_mul p (unit_central ab) sa ae ud ed
  have ne : a≠t := by
    intro eq
    subst t
    exact nx ((ball_compact_unit law row).mp
      (PencilMoves.cancel_factor p.incidence.rays (above_unit p ea) ud ae))
  exact norm_strict_left p anc ⟨(norm_test p anc _ _).mpr le,ne⟩ tb

theorem lift_response (law : ReturnsAt K e f o) (row : K x x d)
    (resp : Response K e f x i j w) (n : Nat) :
    ∃ u v, Power (Links K) e f d (i*n) u ∧ Power (Links K) e f w (j*n) v ∧
      Times (Links K) e f u v e := by
  obtain ⟨p,_,ab,_⟩ := geometry law
  obtain ⟨_,_,a,b,other,da,wb,bal⟩ := resp
  obtain rfl := datum_functional law.datum _ _ _ _ other row
  obtain ⟨u,au,ru,_⟩ := powers p (product_axes bal).1 n
  obtain ⟨v,bv,rv,_⟩ := powers p (product_axes bal).2 n
  obtain ⟨z,uv⟩ := p.product ru rv
  have pe := rational_product p ab (ab bal) au bv uv
  obtain ⟨_,_,_,only⟩ := powers p (show Radial (Links K) e e from .inl rfl) n
  have ePow (l : Nat) : Power (Links K) e f e l e := by
    induction l with
    | zero => exact ⟨.inl rfl,rfl⟩
    | succ _ ih => exact ⟨e,ih,p.unit_left (.inl rfl)⟩
  have ze := (only _ pe).trans (only _ (ePow n)).symm
  exact ⟨u,v,multiply_exponents p da au,multiply_exponents p wb bv,ze ▸ uv⟩

/-- Preserving just one noncentral relative weight already forces the
    same rational inverse temperature, up to common rescaling of indices. -/
theorem rigidity (law : ReturnsAt K e f o) (nx : ¬ Origin (Links K) x)
    {l m : Nat} (one : Response K e f x i j w) (two : Response K e f x l m w) :
    i*m=l*j := by
  obtain ⟨p,_,_,_⟩ := geometry law
  obtain ⟨d,_,row,_⟩ := Release.rises law x
  obtain ⟨a,u,pa,pu,au⟩ := lift_response law row one m
  obtain ⟨b,v,pb,pv,bv⟩ := lift_response law row two j
  have vw : Power (Links K) e f w (j*m) v := (Nat.mul_comm m j) ▸ pv
  obtain ⟨_,_,_,only⟩ := powers p (norm_square_fixed p one.1).1 (j*m)
  have vu := (only v vw).trans (only u pu).symm
  subst v
  have eq := p.cancel_right (live_right p au p.unit) au bv
  exact Nat.le_antisymm
    (Nat.le_of_not_gt (fun lt => (strict_power law row nx lt pb pa).2 eq.symm))
    (Nat.le_of_not_gt (fun lt => (strict_power law row nx lt pa pb).2 eq))

#print axioms first
#print axioms strict_power
#print axioms lift_response
#print axioms rigidity
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Temperature
