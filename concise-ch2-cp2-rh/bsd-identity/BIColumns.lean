import BIPass
import BIProduct
import BIMixed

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


variable {C : X → X → X → X → X → X → X → X → X → X → Prop}
variable {A B E F : X}

/-- Take the old area directly from the two columns. Use that same
    target on both slots. The last four outputs are first changes. -/
def BIColumns (Q : X → X → Prop) (e o : X)
    (C : X → X → X → X → X → X → X → X → X → X → Prop)
    (z x j y k A B E F : X) : Prop :=
  ∃ u h v g U H V G n, C z z u h v g U H V G ∧ Area Q e o u h v g n ∧
    BIPass Q e o n u h v g U H V G x j A B ∧ BIPass Q e o n g v h u G V H U k y F E

def BIArea (Q : X → X → Prop) (e o : X)
    (C : X → X → X → X → X → X → X → X → X → X → Prop) (z m : X) : Prop :=
  ∃ x j y k A B E F, BIColumns Q e o C z x j y k A B E F ∧ Area Q e o x j y k m

/-- Constant and linear terms of the area vanish when both residual
    columns vanish. The quadratic term is the area of their changes. -/
def BISecond (Q : X → X → Prop) (e o : X)
    (C : X → X → X → X → X → X → X → X → X → X → Prop) (z l : X) : Prop :=
  ∃ x j y k A B E F, BIColumns Q e o C z x j y k A B E F ∧
    SameRow Q x o ∧ SameRow Q j o ∧ SameRow Q y o ∧ SameRow Q k o ∧ Area Q e o A B E F l

def BIOrderTwo (Q : X → X → Prop) (e o : X)
    (C : X → X → X → X → X → X → X → X → X → X → Prop) (z : X) : Prop :=
  ∃ l, BISecond Q e o C z l ∧ ¬ SameRow Q l o

theorem bi_columns (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (seq : HVSequence Q e o i q C) (rz : Aligned Q e z) :
    ∃ x j y k A B E F, BIColumns Q e o C z x j y k A B E F := by
  obtain ⟨u,h,v,g,U,H,V,G,path⟩ := hv_total w seq rz rz
  obtain ⟨_,_,ru,rh,rv,rg,rU,rH,rV,rG,n,_,_,_,area,_⟩ := hv_area w hi (hv_diagonal seq path)
  obtain ⟨x,j,A,B,one⟩ := bi_pass w ru rh rU rH n v g V G
  obtain ⟨k,y,F,E,two⟩ := bi_pass w rg rv rG rV n h u H U
  exact ⟨x,j,y,k,A,B,E,F,u,h,v,g,U,H,V,G,n,path,area,one,two⟩

/-- On any representatives the output area is the norm times the
    trace squared. At a zero, the same law applies to the first changes
    with the trace change in place of the trace. -/
theorem bi_areas (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (seq : HVSequence Q e o i q C) (qn : NormAt Q e o q n)
    (val : HVAt Q C z z c t) (cc : am_mul Q e o c c a) (an' : am_mul Q e o a n m)
    (tt : am_mul Q e o t t b) (bn : am_mul Q e o b n l)
    (cols : BIColumns Q e o C z x j y k A B E F) :
    Area Q e o x j y k m ∧ (SameRow Q c o →
      SameRow Q x o ∧ SameRow Q j o ∧ SameRow Q y o ∧ SameRow Q k o ∧ Area Q e o A B E F l) := by
  obtain ⟨u,h,v,g,U,H,V,G,p,path,area,one,two⟩ := cols
  obtain ⟨_,_,ru,rh,rv,rg,rU,rH,rV,rG,_,_,norm,_,old,a₁,a₂⟩ := hv_area w hi (hv_diagonal seq path)
  have np := am_trans (norm_unique w qn norm) (area_unique w old area)
  obtain ⟨_,_,_,_,_,_,_,_,orig,add,change⟩ := val
  obtain ⟨uu,_,_,gg,dU,_,_,dG⟩ := hv_single w seq orig path
  have tr := (ag_rows w uu gg am_refl).mp add
  have dt := (ag_rows w dU dG am_refl).mp change
  obtain ⟨cx,cj⟩ := bi_factor w ru rh rg area tr one
  obtain ⟨ck,cy⟩ := bi_factor w rg rv ru (bi_reverse w rh rg area) (an_swap w tr) two
  refine ⟨bi_det w area cx cy cj ck cc (am_move w an' am_refl np am_refl),?_⟩
  intro co
  have root := (ag_rows w am_refl am_refl co).mp tr
  obtain ⟨_,r₁,r₂⟩ := bi_mixed_swap w ru rg rh rv rU rG rH rV a₁ a₂
  obtain ⟨_,base,_,other⟩ := one
  obtain ⟨_,end',_,last⟩ := two
  have tA := bi_mixed_diag w ru rg rh rv rU rG rH rV root dt a₁ a₂ base
  have tB := bi_mixed_off w ru rg rh rv rU rG rH rV root dt other
  have tF := bi_mixed_diag w rg ru rv rh rG rU rV rH (an_swap w root) (an_swap w dt) r₁ r₂ end'
  have tE := bi_mixed_off w rg ru rv rh rG rU rV rH (an_swap w root) (an_swap w dt) last
  exact ⟨(am_zero w cx).mpr (.inl co),(am_zero w cj).mpr (.inl co),
    (am_zero w cy).mpr (.inl co),(am_zero w ck).mpr (.inl co),
    bi_det w area tA tE tB tF tt (am_move w bn am_refl np am_refl)⟩

#print axioms BIColumns
#print axioms BIArea
#print axioms BISecond
#print axioms BIOrderTwo
#print axioms bi_columns
#print axioms bi_areas
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
