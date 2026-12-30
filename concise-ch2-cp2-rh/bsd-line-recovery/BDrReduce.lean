import BDrSigns

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {E₀ : X → Prop}

variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- Subtracting the common cubes leaves A(x+u)+2B. -/
theorem bdr_reduce (w : rw_marked Q e o f M D P)
    (pt : BUPoint Q e o A B x y) (next : BUPoint Q e o A B u v)
    (yy : am_mul Q e o y y c) (vv : am_mul Q e o v v d)
    (dc : IntrinsicSum Q d c l)
    (xu : IntrinsicSum Q x u s) (As : am_mul Q e o A s t)
    (BB : IntrinsicSum Q B B b) (tb : IntrinsicSum Q t b k) :
    ∃ r a i, hs_cube Q e o x r ∧ hs_cube Q e o u a ∧
      IntrinsicSum Q a r i ∧ IntrinsicSum Q i k l := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨_,_,r,_,h,_,_,xr,Ax,rx,hB,Y,yo⟩ := pt
  obtain ⟨_,_,a,_,j,_,_,ua,Au,au,jB,V,vo⟩ := next
  obtain ⟨i,ar⟩ := plus a r
  obtain ⟨m,jh⟩ := plus j h
  have hc := (ag_rows w am_refl am_refl
    (am_trans (am_rev ((rc_add_zero w am_refl).mp yo)) (am_congr w Y yy am_refl am_refl))).mp hB
  have jd := (ag_rows w am_refl am_refl
    (am_trans (am_rev ((rc_add_zero w am_refl).mp vo)) (am_congr w V vv am_refl am_refl))).mp jB
  have it := bp_grid w au rx jh ar (ag_distrib w (an_swap w xu) Au Ax As)
  have mb := bp_grid w jd hc dc jh BB
  exact ⟨r,a,i,xr,ua,ar,an_swap w
    (defect_assoc w (an_swap w tb) (an_swap w it) (an_swap w mb))⟩

theorem bdr_remove (w : rw_marked Q e o f M D P)
    (left : ∃ r a i, hs_cube Q e o x r ∧ hs_cube Q e o u a ∧
      IntrinsicSum Q a r i ∧ IntrinsicSum Q i k l)
    (right : ∃ r a i, hs_cube Q e o x r ∧ hs_cube Q e o u a ∧
      IntrinsicSum Q a r i ∧ IntrinsicSum Q i h m)
    (lm : SameRow Q l m) : SameRow Q k h := by
  obtain ⟨_,_,_,⟨_,xx,xr⟩,⟨_,uu,ua⟩,ar,ik⟩ := left
  obtain ⟨_,_,_,⟨_,XX,XR⟩,⟨_,UU,UA⟩,AR,IH⟩ := right
  have rr := am_congr w xr XR am_refl (am_congr w xx XX am_refl am_refl)
  have aa := am_congr w ua UA am_refl (am_congr w uu UU am_refl am_refl)
  have ii := (an_group w).single ((ag_rows w aa rr am_refl).mp ar) AR
  exact (an_group w).cancel ((ag_rows w ii am_refl am_refl).mp ik) IH lm

#print axioms bdr_reduce
#print axioms bdr_remove
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
