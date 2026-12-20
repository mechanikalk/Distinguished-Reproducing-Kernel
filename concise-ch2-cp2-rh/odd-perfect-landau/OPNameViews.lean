import OPNameAxis

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Lift a visible row by matching its old reading at the evaluated
    direction. The constant name of the match realizes every entry. -/
theorem op_name_views_up (e : X) {R : X → X → Prop} (h : SameViews Q R) :
    SameViews (OPNames Q e) (OPNames R e) := by
  have lift {A B : X → X → Prop}
      (same : ∀ k p, VisibleRows A k p ↔ VisibleRows B k p)
      (k : X → X) (p : (X → X) → Prop) :
      VisibleRows (OPNames A e) k p → VisibleRows (OPNames B e) k p := by
    rintro ⟨x,kx,row⟩
    obtain ⟨a,ka,matchRow⟩ := (same (k e) (A (x e))).mp
      ⟨x e,op_name_axis.mp kx,fun _ => Iff.rfl⟩
    exact ⟨fun _ => a,(op_name_axis (Q := B) (e := e) (k := k) (x := fun _ => a)).mpr ka,
      fun t => (matchRow (t e)).trans (row t)⟩
  have both {A B : X → X → Prop}
      (same : ∀ k p, VisibleRows A k p ↔ VisibleRows B k p) :
      ∀ k p, VisibleRows (OPNames A e) k p ↔ VisibleRows (OPNames B e) k p :=
    fun k p => ⟨lift same k p,lift (A := B) (B := A) (fun i t => (same i t).symm) k p⟩
  exact ⟨both h.1,both (A := fun a b => Q b a) (B := fun a b => R b a) h.2⟩

/-- In its own direction every row of S is visible. Matching it in
    the old table makes it constant on names with the same value.
    The transposed argument then determines the other input too. -/
theorem op_name_views_down (e : X) {S : (X → X) → (X → X) → Prop}
    (h : SameViews (OPNames Q e) S) :
    ∃ R : X → X → Prop, SameViews Q R ∧ ∀ x y, S x y ↔ R (x e) (y e) := by
  let C := fun (a : X) (_ : X) => a
  let R := fun a b => S (C a) (C b)
  have entry (x y : X → X) : S x y ↔ R (x e) (y e) := by
    obtain ⟨i,_,row⟩ := (h.1 x (S x)).mpr
      ⟨x,.inl (fun _ => Iff.rfl),fun _ => Iff.rfl⟩
    obtain ⟨j,_,col⟩ := (h.2 (C (y e)) (fun t => S t (C (y e)))).mpr
      ⟨C (y e),.inl (fun _ => Iff.rfl),fun _ => Iff.rfl⟩
    have right := (row y).symm.trans (row (C (y e)))
    exact right.trans ((col x).symm.trans (col (C (x e))))
  have project {A B : X → X → Prop} {U : (X → X) → (X → X) → Prop}
      (same : ∀ k p, VisibleRows (OPNames A e) k p ↔ VisibleRows U k p)
      (fact : ∀ x y, U x y ↔ B (x e) (y e)) (k : X) (p : X → Prop) :
      VisibleRows A k p ↔ VisibleRows B k p := by
    have axis (x : X → X) : Contact.A U (C k) x ↔ Contact.A B k (x e) := by
      constructor
      · rintro (row|miss)
        · exact .inl (fun t => (fact x (C t)).symm.trans
            ((row (C t)).trans (fact (C k) (C t))))
        exact .inr (fun ⟨t,kt,xt⟩ =>
          miss ⟨C t,(fact (C k) (C t)).mpr kt,(fact x (C t)).mpr xt⟩)
      rintro (row|miss)
      · exact .inl (fun t => (fact x t).trans ((row (t e)).trans (fact (C k) t).symm))
      exact .inr (fun ⟨t,kt,xt⟩ => miss ⟨t e,(fact (C k) t).mp kt,(fact x t).mp xt⟩)
    constructor
    · rintro ⟨x,kx,row⟩
      obtain ⟨y,ky,yp⟩ := (same (C k) (fun t => p (t e))).mp
        ⟨C x,(op_name_axis (Q := A) (e := e) (k := C k) (x := C x)).mpr kx,fun t => row (t e)⟩
      exact ⟨y e,(axis y).mp ky,fun t => (fact y (C t)).symm.trans (yp (C t))⟩
    rintro ⟨x,kx,row⟩
    obtain ⟨y,ky,yp⟩ := (same (C k) (fun t => p (t e))).mpr
      ⟨C x,(axis (C x)).mpr kx,fun t => (fact (C x) t).trans (row (t e))⟩
    exact ⟨y e,op_name_axis.mp ky,fun t => yp (C t)⟩
  refine ⟨R,⟨project (A := Q) (B := R) h.1 entry,?_⟩,entry⟩
  exact project (A := fun a b => Q b a) (B := fun a b => R b a)
    (U := fun x y => S y x) h.2 (fun x y => entry y x)

#print axioms op_name_views_up
#print axioms op_name_views_down
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
