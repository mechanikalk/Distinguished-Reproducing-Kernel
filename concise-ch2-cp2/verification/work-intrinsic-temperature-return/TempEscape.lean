import TempWeights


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

/-- A bound on the number of steps depends on the mark alone.
    It applies both to cooling at a returned point and to moving
    along the diagonal at any temperature up to saturation. -/
theorem escape (p : Spine Q e f o) (anc : Anchor Q e) (mk : Mark Q e m) :
    ∃ n : Nat, ∀ i, n ≤ i → ∀ A : Nat → X → Prop,
      (∀ j x, A j x → NormBelow Q e f e x) →
      (∀ j y, A (j+1) y → ∃ x z, A j x ∧ Plus Q e f x e z ∧ NormBelow Q e f z y) →
      ∀ y, A i y → NormLess Q e m y := by
  have op := Seed.moves p.incidence p.moves
  refine mk.induction (fun t => ∃ n : Nat, ∀ i, n ≤ i → ∀ A : Nat → X → Prop,
    (∀ j x, A j x → NormBelow Q e f e x) →
    (∀ j y, A (j+1) y → ∃ x z, A j x ∧ Plus Q e f x e z ∧ NormBelow Q e f z y) →
    ∀ y, A i y → NormLess Q e t y) ?_ ?_
  · intro t ht
    refine ⟨0,?_⟩
    intro i _ A lo _ y hy
    have oe := op.commute p.origin (op.plus_zero (a:=e) (.inl rfl) ht)
    have less : NormLess Q e t e :=
      ⟨(norm_test p anc _ _).mpr ⟨e,unit_square p,oe⟩,(norm_strict p oe).mpr p.unit⟩
    exact norm_strict_left p anc less (lo _ _ hy)
  rintro a b _ ⟨n,ih⟩ add
  refine ⟨n+1,?_⟩
  intro i hi A lo step y hy
  cases i with
  | zero => exact (Nat.not_succ_le_zero n hi).elim
  | succ i =>
    obtain ⟨x,z,hx,inc,zy⟩ := step i y hy
    have lt := ih i (Nat.le_of_succ_le_succ hi) A lo step x hx
    have ea := op.commute p.origin ((p.incidence.projective_plus p.moves _ _ _).mp add)
    have ex := op.commute p.origin inc
    have bz := (norm_add_iff p ea ex).mpr ((norm_test p anc _ _).mp lt.1)
    have ne : b≠z := fun eq => lt.2 (op.cancel p.origin (eq ▸ ea) ex)
    exact norm_strict_left p anc ⟨(norm_test p anc _ _).mpr bz,ne⟩ zy

/-- A diagonal reading d of a returned point is at least two. Hence
    the next power of d exceeds the present power by at least one. -/
theorem gain (law : ReturnsAt K e f o) (out : K a a x) (row : K x x d)
    (pow : Power (Links K) e f d i b) (mul : Times (Links K) e f b d c) :
    ∃ z, Plus (Links K) e f b e z ∧ NormBelow (Links K) e f z c := by
  obtain ⟨p,anc,ab,_⟩ := geometry law
  have op := Seed.moves p.incidence p.moves
  obtain ⟨sb,eb⟩ := at_power law row pow
  have rb := (product_axes mul).1
  have re : Radial (Links K) e e := .inl rfl
  obtain ⟨t,dbl⟩ := op.sum_exists p.origin re re
  obtain ⟨u,bt⟩ := p.product rb dbl.1
  have bb := p.left_dist dbl (p.unit_right rb) (p.unit_right rb) bt
  obtain ⟨z,bz⟩ := op.sum_exists p.origin rb re
  exact ⟨z,bz,norm_trans p anc ((norm_add_iff p bz bb).mpr eb)
    (norm_mul p (unit_central ab) sb bt mul (twice law out row dbl))⟩

/-- A vanishing test is stated multiplicatively to avoid division by zero.
    If m < b and b*w ≤ 1, then m*w < 1 for any positive w. -/
theorem small (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (mb : NormLess Q e m b) (sw : SquareValue Q e f w) (nw : ¬ Origin Q w)
    (wb : Times Q e f w b c) (ce : NormBelow Q e f c e) :
    ∃ u, Times Q e f m w u ∧ NormLess Q e u e := by
  have le := (norm_test p anc _ _).mp mb.1
  obtain ⟨u,mw⟩ := p.product (show Radial Q e m from by
    obtain ⟨_,_,add⟩ := le
    exact ((p.incidence.projective_plus p.moves _ _ _).mpr add).1) (product_axes wb).1
  have uc := norm_mul p (unit_central ab) sw (ab mw) wb le
  have ne : u≠c := by
    intro eq
    subst u
    exact mb.2 (PencilMoves.cancel_factor p.incidence.rays nw (ab mw) wb)
  exact ⟨u,mw,norm_strict_left p anc ⟨(norm_test p anc _ _).mpr uc,ne⟩ ce⟩

theorem cold (law : ReturnsAt K e f o) (mk : Mark (Links K) e m) :
    ∃ n : Nat, ∀ i, n ≤ i → ∀ a x w, K a a x → Weight K e f x i w →
      ∃ u, Times (Links K) e f m w u ∧ NormLess (Links K) e u e := by
  obtain ⟨p,anc,ab,_⟩ := geometry law
  obtain ⟨n,get⟩ := escape p anc mk
  refine ⟨n,?_⟩
  intro i le a x w out h
  obtain ⟨sw,nw⟩ := positive law h
  obtain ⟨d,b,row,pow,inv⟩ := h
  apply small p anc ab _ sw nw (ab inv) (norm_refl p (.inl rfl))
  refine get i le (Power (Links K) e f d) (fun _ _ pr => (at_power law row pr).2) ?_ b pow
  rintro j y ⟨v,pr,vy⟩
  exact ⟨v,(gain law out row pr vy).imp fun _ t => ⟨pr,t⟩⟩

#print axioms escape
#print axioms gain
#print axioms small
#print axioms cold
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Temperature
