import SignedExactReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Concise.NativeIncidencePlane (Origin Radial)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

variable {X : Type} {Q : X → X → Prop}
variable {e o c d x y z u v a b : X} {K L : X → X → X → Prop}
variable {H : X → X → Prop}

/-- A row change that keeps every column in place either preserves
    the row or starts at a blank. No negative contact is assumed. -/
theorem hs_exact_split (p : pmv_pair Q H Eq) (xy : H x y) :
    SameRow Q x y ∨ Origin Q x := by
  have xx : Aligned Q x x := ⟨x,.inl rfl,fun _ => Iff.rfl⟩
  obtain ⟨a,rfl|none,ay⟩ := (p.1.2.2 xy x).mp xx
  · exact .inl ay
  exact .inr (fun t xt => none ⟨t,xt,(ay t).mpr (p.2.2 xy (Eq.refl t) xt)⟩)

/-- A fixed column forces the image of the unit to agree with
    that unit. Enlarge the correspondence by equivalent names to
    obtain the very same representative in the multiplication. -/
theorem hs_exact_product (live : ¬ Origin Q e) (p : pmv_pair Q H Eq)
    (xy : H x y) : am_mul Q e o e x y := by
  obtain ⟨u,eu⟩ := p.1.1 e
  have row := (hs_exact_split p eu).resolve_right live
  exact .inr ⟨_,Eq,hs_exact_saturate p,⟨u,eu,fun t => (row t).symm⟩,
    ⟨y,xy,fun _ => Iff.rfl⟩⟩

/-- Return at a single coefficient forces every positive
    correspondence with columns fixed to preserve all rows.
    At a blank the earlier zero answer supplies the missing test. -/
theorem hs_exact_motion (zero : Origin (Links K) o) (unit : ConstantRow K o e)
    (one : ∀ i, K o o i → SameRow (Links K) e i)
    (hit : K a b o) (single : ∀ i, K a b i → SameRow (Links K) i o)
    (returned : ∃ c, ∀ i j z, hs_rescale (Links K) e o c K i j z ↔ K i j z)
    (p : pmv_pair (Links K) H Eq) (xy : H x y) : SameRow (Links K) x y := by
  rcases hs_exact_split p xy with row|blank
  · exact row
  have law := hs_exact_return unit (fun i r => one i (r o)) returned
  have same := (law e).mpr (fun _ => Iff.rfl)
  have live : ¬ Origin (Links K) e := fun h => hs_exact_distinct zero unit same
    (fun t => ⟨fun k => (h t k).elim,fun k => (zero t k).elim⟩)
  have ox : SameRow (Links K) o x :=
    fun t => ⟨fun k => (zero t k).elim,fun k => (blank t k).elim⟩
  have out := (same a b y).mp
    ⟨x,hs_exact_closed same hit ox,hs_exact_product live p xy⟩
  exact fun t => (ox t).symm.trans (single y out t).symm

/-- Compare each direction and each affirmative contact just once.
    The conjunction is itself a total, onto row correspondence
    containing every possible forward move with columns fixed. -/
theorem hs_exact_largest (Q : X → X → Prop) :
    let R (x y : X) := (∀ k, Aligned Q k x ↔ Aligned Q k y) ∧ (∀ k, Q x k → Q y k)
    pmv_pair Q R Eq ∧ ∀ H, pmv_pair Q H Eq → ∀ x y, H x y → R x y := by
  intro R
  have refl (t : X) : R t t := ⟨fun _ => Iff.rfl,fun _ h => h⟩
  refine ⟨⟨⟨fun i => ⟨i,refl i⟩,fun i => ⟨i,refl i⟩,fun h => h.1⟩,
    ⟨fun i => ⟨i,rfl⟩,fun i => ⟨i,rfl⟩,?_⟩,?_⟩,?_⟩
  · rintro _ _ rfl _
    exact Iff.rfl
  · rintro _ _ _ _ h rfl k
    exact h.2 _ k
  exact fun _ p _ _ xy => ⟨p.1.2.2 xy,fun k => p.2.2 xy (Eq.refl k)⟩

/-- With these two unambiguous readings the largest correspondence
    is exactly equality of rows. No choice of an action is needed. -/
theorem hs_exact_all (zero : Origin (Links K) o) (unit : ConstantRow K o e)
    (one : ∀ i, K o o i → SameRow (Links K) e i)
    (hit : K a b o) (single : ∀ i, K a b i → SameRow (Links K) i o)
    (returned : ∃ c, ∀ i j z, hs_rescale (Links K) e o c K i j z ↔ K i j z) :
    SameRow (Links K) x y ↔
      (∀ k, Aligned (Links K) k x ↔ Aligned (Links K) k y) ∧
      (∀ k, Links K x k → Links K y k) := by
  constructor
  · intro row
    refine ⟨?_,fun k => (row k).mp⟩
    intro k
    constructor
    · rintro ⟨i,r,ix⟩
      exact ⟨i,r,fun t => (ix t).trans (row t)⟩
    rintro ⟨i,r,iy⟩
    exact ⟨i,r,fun t => (iy t).trans (row t).symm⟩
  exact hs_exact_motion zero unit one hit single returned (hs_exact_largest (Links K)).1

/-- The previously supplied universal kernel-preservation test
    reduces to the requirement that names of one row are
    interchangeable as first inputs. Neither side requires choosing a preferred name. -/
theorem hs_exact_scope (zero : Origin (Links K) o) (unit : ConstantRow K o e)
    (one : ∀ i, K o o i → SameRow (Links K) e i)
    (hit : K a b o) (single : ∀ i, K a b i → SameRow (Links K) i o)
    (returned : ∃ c, ∀ i j z, hs_rescale (Links K) e o c K i j z ↔ K i j z) :
    (∀ H, pmv_pair (Links K) H Eq → ∀ x u, H x u → ∀ y z, K x y z ↔ K u y z) ↔
    (∀ x u, SameRow (Links K) x u → ∀ y z, K x y z ↔ K u y z) := by
  constructor
  · intro all i j ij
    exact all _ (hs_exact_largest (Links K)).1 i j
      ((hs_exact_all zero unit one hit single returned).mp ij)
  exact fun names _ p _ _ ij =>
    names _ _ (hs_exact_motion zero unit one hit single returned p ij)

#print axioms hs_exact_split
#print axioms hs_exact_product
#print axioms hs_exact_motion
#print axioms hs_exact_largest
#print axioms hs_exact_all
#print axioms hs_exact_scope
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
