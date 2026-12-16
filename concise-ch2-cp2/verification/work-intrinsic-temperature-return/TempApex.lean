import TempCooling
import TempBall

/-! A diagonal strictly above the unit forces cooling estimates at the
corresponding fixed point. Only the ratio of the tolerance mark to the
gap above the unit needs a bounding mark. -/

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Temperature
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Plus Times Power)
open PencilMoves (product_axis zero_axis)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
open Growth Release

variable {X : Type} {K : X → X → X → Prop} {e f o x d g m k : X}

/-- Bernoulli's estimate in strict form. Incrementing the mark adds g
    to the lower bound while the power grows by at least g. -/
theorem gap_power (law : ReturnsAt K e f o) (row : K x x d)
    (sg : SquareValue (Links K) e f g) (gap : Plus (Links K) e f e g d)
    (mk : Mark (Links K) e k) :
    ∃ n : Nat, ∃ b z, Power (Links K) e f d n b ∧ Times (Links K) e f k g z ∧
      NormLess (Links K) e z b := by
  obtain ⟨p,anc,ab,_⟩ := geometry law
  have op := Seed.moves p.incidence p.moves
  have rg := (norm_square_fixed p sg).1
  refine mk.induction (fun u => ∃ n : Nat, ∃ b z, Power (Links K) e f d n b ∧
    Times (Links K) e f u g z ∧ NormLess (Links K) e z b) ?_ ?_
  · intro u hu
    obtain rfl := p.pin hu
    have oe := op.commute p.origin (op.plus_zero (a:=e) (.inl rfl) p.origin)
    exact ⟨0,e,_,⟨gap.1,rfl⟩,p.times_zero_left rg,
      (norm_test p anc _ _).mpr ⟨e,unit_square p,oe⟩,(norm_strict p oe).mpr p.unit⟩
  rintro u v _ ⟨n,b,z,pow,ug,lt⟩ add
  have step := (p.incidence.projective_plus p.moves _ _ _).mp add
  obtain ⟨z',vg⟩ := p.product step.1 rg
  have zz := op.commute p.origin (p.right_dist step ug (p.unit_left rg) vg)
  obtain ⟨sb,eb⟩ := at_power law row pow
  have rb := (norm_square_fixed p sb).1
  obtain ⟨c,bd⟩ := p.product rb gap.1
  obtain ⟨a,bg⟩ := p.product rb rg
  have bc := p.left_dist gap (p.unit_right rb) bg bd
  obtain ⟨y,by'⟩ := op.sum_exists p.origin rb rg
  have gy := op.commute p.origin by'
  have zy := (norm_add_iff p zz gy).mpr ((norm_test p anc _ _).mp lt.1)
  have ne : z'≠y := fun eq => lt.2 (op.cancel p.origin (eq ▸ zz) gy)
  have ga := norm_mul p (unit_central ab) sg (p.unit_right rg) (ab bg) eb
  exact ⟨n+1,c,z',⟨b,pow,bd⟩,vg,norm_strict_left p anc
    ⟨(norm_test p anc _ _).mpr zy,ne⟩ ((norm_add_iff p by' bc).mpr ga)⟩

/-- Away from the origin every fixed point eventually has response
    smaller than any prescribed reciprocal mark as temperature drops. -/
theorem off_axis (law : ReturnsAt K e f o)
    (bound : ∀ t, SquareValue (Links K) e f t →
      ∃ a, Mark (Links K) e a ∧ NormBelow (Links K) e f t a)
    (nx : ¬ Origin (Links K) x) (mk : Mark (Links K) e m) :
    ∃ n : Nat, ∀ i j : Nat, 1 ≤ j → n*j ≤ i → ∀ w, Response K e f x i j w →
      ∃ z, Times (Links K) e f m w z ∧ NormLess (Links K) e z e := by
  obtain ⟨p,anc,ab,_⟩ := geometry law
  obtain ⟨d,_,row,_⟩ := Release.rises law x
  obtain ⟨g,sg,gap⟩ := (diagonal law row).2.1
  have ng := (norm_strict p gap).mp (fun eq => nx ((ball_compact_unit law row).mp eq.symm))
  obtain ⟨y,_,yg,_⟩ := p.divide_right (norm_square_fixed p sg).1 ng mk.radial
  have sy := square_remove p (unit_central ab) sg ng (ab yg) (nonnegative p anc mk)
  obtain ⟨a,ma,ya⟩ := bound y sy
  obtain ⟨n,b,z,pow,ag,zb⟩ := gap_power law row sg gap ma
  have mz := norm_mul p (unit_central ab) sg (ab yg) (ab ag) ya
  have mb := norm_strict_right p anc mz zb
  refine ⟨n,?_⟩
  intro i j hj le w resp
  have rb := (norm_square_fixed p (at_power law row pow).1).1
  obtain ⟨_,wb⟩ := p.product (norm_square_fixed p resp.1).1 rb
  exact small p anc ab mb resp.1 (responsive law hj resp) wb
    (comparison law hj le resp row pow wb)

#print axioms gap_power
#print axioms off_axis
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Temperature
