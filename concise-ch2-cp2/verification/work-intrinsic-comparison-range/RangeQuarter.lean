import RangeNext
import RangeThermal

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

/-- At inverse temperature 2i, the least scale resolving one point
    is exactly the i-th power of its compact diagonal. -/
theorem weight_iff (law : ReturnsAt K e f o) (row : K x x a)
    (pow : Power (Links K) e f a i r) :
    (∃ w u, Weight K e f x i w ∧ Times (Links K) e f m w u ∧ NormBelow (Links K) e f e u) ↔
      NormBelow (Links K) e f r m := by
  obtain ⟨p,anc,ab,_⟩ := Release.geometry law
  obtain ⟨w,wt,sw,nw,only⟩ := weight law x i
  have inv : Times (Links K) e f r w e := by
    obtain ⟨b,s,ky,hs,bal⟩ := wt
    obtain rfl := datum_functional law.datum _ _ _ _ row ky
    obtain ⟨_,_,_,single⟩ := powers p (norm_square_fixed p (diagonal law row).1).1 i
    exact (single _ hs).trans (single _ pow).symm ▸ bal
  constructor
  · rintro ⟨v,u,wv,mv,eu⟩
    have eq := only _ wv
    subst v
    exact (norm_mul_iff p (unit_central ab) sw nw (ab inv) (ab mv)).mp eu
  rintro ⟨v,sv,add⟩
  obtain ⟨u,mw⟩ := p.product add.1 (norm_square_fixed p sw).1
  exact ⟨w,u,wt,mw,norm_mul p (unit_central ab) sw (ab inv) (ab mw) ⟨v,sv,add⟩⟩

/-- At a positive exponent the scale D(x)^i resolves exactly the points
    preceding x. This describes the cut using just the table. -/
theorem power_cut (law : ReturnsAt K e f o) (hi : 1 ≤ i) (row : K x x a)
    (pow : Power (Links K) e f a i r) :
    (∃ w u, Weight K e f y i w ∧ Times (Links K) e f r w u ∧ NormBelow (Links K) e f e u) ↔
      Precedes K y x := by
  obtain ⟨p,anc,ab,_⟩ := Release.geometry law
  obtain ⟨b,_,ky,_⟩ := Release.rises law y
  obtain ⟨sa,_,na⟩ := diagonal law row
  have sb := (diagonal law ky).1
  obtain ⟨s,hs,_⟩ := powers p (norm_square_fixed p sb).1 i
  exact (weight_iff law ky hs).trans
    ((power_order p anc ab sb sa na hi hs pow).trans (precedes_iff law ky row).symm)

/-- A scale resolves the whole lower set of x exactly when it is at
    least D(x)^i. No choice of weights simultaneously on the set is needed. -/
theorem power_scale (law : ReturnsAt K e f o) (row : K x x a)
    (pow : Power (Links K) e f a i r) :
    (∀ y, Precedes K y x → ∃ w u, Weight K e f y i w ∧
      Times (Links K) e f m w u ∧ NormBelow (Links K) e f e u) ↔
    NormBelow (Links K) e f r m := by
  obtain ⟨p,anc,ab,_⟩ := Release.geometry law
  refine ⟨fun all => (weight_iff law row pow).mp (all x (reflexive law x)),?_⟩
  intro rm y yx
  obtain ⟨b,_,ky,_⟩ := Release.rises law y
  have sb := (diagonal law ky).1
  obtain ⟨s,hs,_⟩ := powers p (norm_square_fixed p sb).1 i
  have ba := (precedes_iff law ky row).mp yx
  have sr := power_monotone p anc ab sb (diagonal law row).1 hs pow ba
  exact (weight_iff law ky hs).mpr (norm_trans p anc sr rm)

theorem quarter (law : ReturnsAt K e f o) (row : K x x a) (aa : Times (Links K) e f a a r) :
    (∀ y, Precedes K y x → ∃ w u, Weight K e f y 2 w ∧
      Times (Links K) e f m w u ∧ NormBelow (Links K) e f e u) ↔
    NormBelow (Links K) e f r m := by
  have p := (Release.geometry law).1
  have ra := (product_axes aa).1
  exact power_scale law row (i:=2) ⟨a,⟨e,⟨ra,rfl⟩,p.unit_left ra⟩,aa⟩

theorem enough (law : ReturnsAt K e f o) (row : K x x a) (next : K a a b) :
    ∀ y, Precedes K y x → Interior K e f b y := by
  have p := (Release.geometry law).1
  have sa := (diagonal law row).1
  have ra := (norm_square_fixed p sa).1
  obtain ⟨_,aa⟩ := p.product ra ra
  intro y yx
  obtain ⟨w,u,wt,bw,eu⟩ := (quarter law row aa).mpr (grows_square law sa aa next) y yx
  exact ⟨2,1,w,u,Nat.le_refl 1,(sharp law).mpr (Nat.le_refl 2),(represented law).mpr wt,bw,eu⟩

#print axioms weight_iff
#print axioms power_cut
#print axioms power_scale
#print axioms quarter
#print axioms enough
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range
