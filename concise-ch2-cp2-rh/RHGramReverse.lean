import RHGramScale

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

variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool}
variable {A B C E F G H I J N S T U V W Y Z : X × X × X}

variable {ν : (X × X × X) → (X × X × X) → (X × X × X) → X → Prop}
variable {A' B' C' E' F' G' : X × X × X} {a' b' c' d' i' j' k' l' : X}

variable {A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ : X × X}
variable {R : (X × X) → (X × X) → Prop}

theorem gram_transpose (w : rw_marked Q e o f M D P) (rs : am_star Q e o r s)
    (h : GramCross Q e o sign A₁ A₂ A₃ A₄ r) : GramCross Q e o sign A₃ A₄ A₁ A₂ s := by
  obtain ⟨a,b,c,d,ac,bd,ad,bc,frac⟩ := h
  obtain ⟨_,_,aa,_⟩ := am_star_total w (hs_axis w ac)
  obtain ⟨_,_,bb,_⟩ := am_star_total w (hs_axis w bd)
  obtain ⟨_,_,cc,_⟩ := am_star_total w (hs_axis w ad)
  obtain ⟨_,rd,dd,_⟩ := am_star_total w (hs_axis w bc)
  obtain ⟨i,j,ab,cd,live,sj⟩ := fraction_star w aa bb cc dd rs frac
  exact ⟨_,_,_,_,hs_swap w ac aa,hs_swap w bd bb,hs_swap w bc dd,hs_swap w ad cc,
    i,j,ab,aq_comm w cd rd,live,sj⟩

theorem gram_backward (w : rw_marked Q e o f M D P)
    (law : hs_reversal Q e o sign R)
    (one : R A₁ B₁) (two : R A₂ B₂) (three : R A₃ B₃) (four : R A₄ B₄) :
    GramCross Q e o sign A₃ A₄ A₁ A₂ r ↔ GramCross Q e o sign B₁ B₂ B₃ B₄ r := by
  constructor
  · rintro ⟨a,b,c,d,ca,db,cb,da,i,j,ab,cd,h⟩
    exact ⟨a,b,d,c,(law three one a).mp ca,(law four two b).mp db,
      (law four one d).mp da,(law three two c).mp cb,i,j,ab,aq_comm w cd (hs_axis w da),h⟩
  rintro ⟨a,b,d,c,ac,bd,ad,bc,i,j,ab,dc,h⟩
  exact ⟨a,b,c,d,(law three one a).mpr ac,(law four two b).mpr bd,
    (law three two c).mpr bc,(law four one d).mpr ad,i,j,ab,aq_comm w dc (hs_axis w bc),h⟩

theorem gram_reverse (w : rw_marked Q e o f M D P)
    (law : hs_reversal Q e o sign R)
    (one : R A₁ B₁) (two : R A₂ B₂) (three : R A₃ B₃) (four : R A₄ B₄)
    (rs : am_star Q e o r s) :
    GramCross Q e o sign A₁ A₂ A₃ A₄ r ↔ GramCross Q e o sign B₁ B₂ B₃ B₄ s :=
  Iff.trans ⟨gram_transpose w rs,gram_transpose w (am_star_rev w rs)⟩
    (gram_backward w law one two three four)

/-- Every scalar is a signed four-point reading. The negative face
    here is homogeneous and includes isotropic representatives. -/
theorem gram_chart (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (sign : Bool) (rr : Aligned Q e r) :
    GramCross Q e o sign (r,e) (e,e) (e,o) (o,e) s ↔ s = r := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨z,ez⟩ := hs_sign_total w sign e
  obtain ⟨t,ot⟩ := hs_sign_total w sign o
  have nz : ¬ SameRow Q z o := fun h => am_one_live w ((hs_sign_zero w ez).mp h)
  have ax : hp_coords Q e o f (r,e,o) e :=
    ⟨⟨rr,am_unit,am_null w⟩,o,am_zero_left,(zero e).2⟩
  have bx : hp_coords Q e o f (e,e,o) e :=
    ⟨⟨am_unit,am_unit,am_null w⟩,o,am_zero_left,(zero e).2⟩
  obtain ⟨ac,ad,_⟩ := hs_basis_read w sign ax ez ot
  obtain ⟨bc,bd,_⟩ := hs_basis_read w sign bx ez ot
  obtain ⟨i,rz,_⟩ := am_total w rr z
  have read : GramCross Q e o sign (r,e) (e,e) (e,o) (o,e) r :=
    ⟨r,z,z,e,ac,bd,ad,bc,i,z,rz,am_one_right w (hs_sign_axis w am_unit ez),nz,rz⟩
  exact ⟨fun h => gram_unique w pin h read,fun h => by cases h; exact read⟩

theorem gram_mirror (w : rw_marked Q e o f M D P)
    (sign : Bool) (ra : Aligned Q e A₁.1) :
    ∃ B, hs_mirror Q e o f A₁ B ∧ hs_mirror Q e o f B A₁ ∧
      ∀ C, hs_mirror Q e o f B C → SameRow Q A₁.1 C.1 ∧ SameRow Q A₁.2 C.2 := by
  obtain ⟨B,ab⟩ := hs_mirror_total w (A:=A₁) ra
  have ba := hs_mirror_back w ab
  have law : hs_reversal Q e o sign (hs_mirror Q e o f) := hs_mirror_law w sign
  have total : hs_defined Q e (hs_mirror Q e o f) := fun A => hs_mirror_total w (A:=A)
  have rb := hs_image_axis w law ab ra
  refine ⟨B,ab,ba,?_⟩
  intro C bc
  exact (hs_row_iff w law total rb rb ba bc).mp ⟨am_refl,am_refl⟩

#print axioms gram_transpose
#print axioms gram_backward
#print axioms gram_reverse
#print axioms gram_chart
#print axioms gram_mirror
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
