import TempDiagonal
import TempRational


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

/-- Canonical weight relative to the origin for inverse temperature 2n.
    The normalizing constant cancels. -/
def Weight (K : X → X → X → Prop) (e f x : X) (n : Nat) (w : X) :=
  ∃ d b, K x x d ∧ Power (Links K) e f d n b ∧ Times (Links K) e f b w e

theorem powers (p : Spine Q e f o) (rd : Radial Q e d) (n : Nat) :
    ∃ b, Power Q e f d n b ∧ Radial Q e b ∧ ∀ z, Power Q e f d n z → z=b := by
  induction n with
  | zero => exact ⟨e,⟨rd,rfl⟩,.inl rfl,fun _ h => h.2⟩
  | succ n ih =>
    obtain ⟨a,pow,ra,only⟩ := ih
    obtain ⟨b,mul⟩ := p.product ra rd
    refine ⟨b,⟨a,pow,mul⟩,product_axis mul,?_⟩
    rintro z ⟨u,hu,m⟩
    obtain rfl := only u hu
    exact p.incidence.rays.single m mul

theorem above_unit (p : Spine Q e f o) (eb : NormBelow Q e f e b) : ¬ Origin Q b := by
  obtain ⟨_,sc,add⟩ := eb
  exact norm_sum_live p (unit_square p) sc p.unit add

theorem at_power (law : ReturnsAt K e f o) (row : K x x d)
    (pow : Power (Links K) e f d i b) :
    SquareValue (Links K) e f b ∧ NormBelow (Links K) e f e b := by
  obtain ⟨p,anc,ab,_⟩ := geometry law
  obtain ⟨sd,ed,_⟩ := diagonal law row
  obtain ⟨_,⟨_,rfl⟩,eb⟩ := rational_prefix p anc ab sd ed (Nat.zero_le i) pow
  exact ⟨rational_nonnegative p ab sd pow,eb⟩

theorem weight (law : ReturnsAt K e f o) (x : X) (i : Nat) :
    ∃ w, Weight K e f x i w ∧ SquareValue (Links K) e f w ∧
      (¬ Origin (Links K) w) ∧ ∀ z, Weight K e f x i z → z=w := by
  obtain ⟨p,_,ab,_⟩ := geometry law
  obtain ⟨d,_,row,_⟩ := Release.rises law x
  obtain ⟨b,pow,rb,only⟩ := powers p (norm_square_fixed p (diagonal law row).1).1 i
  obtain ⟨sb,eb⟩ := at_power law row pow
  have nb := above_unit p eb
  obtain ⟨w,_,nw,inv,_⟩ := p.two_sided_inverse rb nb
  refine ⟨w,⟨d,b,row,pow,inv⟩,square_remove p (unit_central ab) sb nb inv (unit_square p),nw,?_⟩
  rintro z ⟨a,c,r,h,v⟩
  obtain rfl := datum_functional law.datum _ _ _ _ r row
  obtain rfl := only c h
  exact PencilMoves.cancel_factor p.incidence.rays nb v inv

theorem positive (law : ReturnsAt K e f o) (h : Weight K e f x i w) :
    SquareValue (Links K) e f w ∧ ¬ Origin (Links K) w := by
  obtain ⟨_,_,sw,nw,only⟩ := weight law x i
  obtain rfl := only w h
  exact ⟨sw,nw⟩

theorem reference (law : ReturnsAt K e f o) (i : Nat) : Weight K e f o i e := by
  have p := (geometry law).1
  have pow : Power (Links K) e f e i e := by
    induction i with
    | zero => exact ⟨.inl rfl,rfl⟩
    | succ _ ih => exact ⟨e,ih,p.unit_left (.inl rfl)⟩
  exact ⟨e,e,law.1.1 o,pow,p.unit_left (.inl rfl)⟩

theorem at_ceiling (law : ReturnsAt K e f o) (row : K x x d) :
    Weight K e f x 1 w ↔ Times (Links K) e f d w e := by
  have p := (geometry law).1
  have rd := (norm_square_fixed p (diagonal law row).1).1
  constructor
  · rintro ⟨a,b,entry,⟨_,⟨_,rfl⟩,m⟩,inv⟩
    obtain rfl := datum_functional law.datum _ _ _ _ entry row
    exact p.incidence.rays.single m (p.unit_left rd) ▸ inv
  intro h
  exact ⟨d,d,row,⟨e,⟨rd,rfl⟩,p.unit_left rd⟩,h⟩

#print axioms Weight
#print axioms powers
#print axioms above_unit
#print axioms at_power
#print axioms weight
#print axioms positive
#print axioms reference
#print axioms at_ceiling
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Temperature
