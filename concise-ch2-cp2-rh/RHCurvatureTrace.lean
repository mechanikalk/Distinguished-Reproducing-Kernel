import RHCurvatureTensor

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
variable {A B C E F G H I J S T U V W Y Z : X}
variable {R S : X → X → Prop} {sign : Bool} {N : X}

/-- Contract the last two slots using the inverse metric columns. -/
def RicciTensor (Q : X → X → Prop) (e o f : X) (sign : Bool) (x y u j s : X) :=
  ∃ i k a b, ChartBack Q e o sign x y e i ∧ ChartBack Q e o sign x y f k ∧
    CurvatureTensor Q e o sign x y u j i e a ∧ CurvatureTensor Q e o sign x y u j k f b ∧
    IntrinsicSum Q a b s

/-- Repeat the same contraction on the remaining two slots. -/
def ScalarTensor (Q : X → X → Prop) (e o f : X) (sign : Bool) (x y s : X) :=
  ∃ i k a b, ChartBack Q e o sign x y e i ∧ ChartBack Q e o sign x y f k ∧
    RicciTensor Q e o f sign x y i e a ∧ RicciTensor Q e o f sign x y k f b ∧
    IntrinsicSum Q a b s

theorem ricci_image :
    RicciTensor Q e o f sign x y u j s ↔
      PlaneTrace Q e o f (CurvatureImage Q e o sign x y u j) s := by
  constructor
  · rintro ⟨i,k,a,b,ei,fk,⟨r,h,p,g,pe⟩,⟨t,m,q,l,qf⟩,ab⟩
    exact ⟨p,q,a,b,⟨i,r,ei,h,g⟩,⟨k,t,fk,m,l⟩,pe,qf,ab⟩
  rintro ⟨p,q,a,b,⟨i,r,ei,h,g⟩,⟨k,t,fk,m,l⟩,pe,qf,ab⟩
  exact ⟨i,k,a,b,ei,fk,⟨r,h,p,g,pe⟩,⟨t,m,q,l,qf⟩,ab⟩

theorem ricci_contract (w : rw_marked Q e o f M D P) :
    RicciTensor Q e o f sign x y u j s ↔ RicciRead Q e o f sign x y u j s := by
  refine ricci_image.trans ⟨?_,?_⟩
  · rintro ⟨i,k,a,b,h,g,ie,kf,ab⟩
    have regular := h
    obtain ⟨_,_,_,_,_,_,_,_,_,base,nd,_⟩ := regular
    obtain ⟨p,gu⟩ := metric_solve w base nd u
    have resp := (response_iff w).mpr gu
    exact ⟨p,resp,i,k,a,b,(curvature_rank w resp).mp h,(curvature_rank w resp).mp g,ie,kf,ab⟩
  rintro ⟨_,resp,i,k,a,b,h,g,ie,kf,ab⟩
  exact ⟨i,k,a,b,(curvature_rank w resp).mpr h,(curvature_rank w resp).mpr g,ie,kf,ab⟩

theorem ricci_tensor (w : rw_marked Q e o f M D P)
    (h : TangentPair Q e o sign x y u j a) (aa : IntrinsicSum Q a a b) (ba : IntrinsicSum Q b a c) :
    RicciTensor Q e o f sign x y u j s ↔ hs_sign Q o sign c s :=
  (ricci_contract w).trans (ricci_signed w h aa ba)

theorem scalar_contract (w : rw_marked Q e o f M D P) :
    ScalarTensor Q e o f sign x y s ↔ ScalarRead Q e o f sign x y s := by
  constructor
  · rintro ⟨i,k,a,b,ei,fk,ir,kt,ab⟩
    exact ⟨i,k,a,b,ei,fk,(ricci_contract w).mp ir,(ricci_contract w).mp kt,ab⟩
  rintro ⟨i,k,a,b,ei,fk,ir,kt,ab⟩
  exact ⟨i,k,a,b,ei,fk,(ricci_contract w).mpr ir,(ricci_contract w).mpr kt,ab⟩

theorem scalar_tensor (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o sign e x e y d) (nd : ¬ SameRow Q d o)
    (two : IntrinsicSum Q e e a) (three : IntrinsicSum Q a e b) (six : IntrinsicSum Q b b c) :
    ScalarTensor Q e o f sign x y s ↔ hs_sign Q o sign c s :=
  (scalar_contract w).trans (scalar_read w base nd two three six)

theorem scalar_regular (w : rw_marked Q e o f M D P) :
    (∃ s, ScalarTensor Q e o f sign x y s) ↔ ¬ hs_pair Q e o sign e x e y o := by
  constructor
  · rintro ⟨_,_,_,_,_,_,_,h,_⟩
    obtain ⟨_,resp,_⟩ := (ricci_contract w).mp h
    exact ((response_iff w).mp resp).1
  intro live
  obtain ⟨_,base⟩ := hs_total w sign am_unit am_unit x y
  have total := (an_group w).reversible.toProbeSum.total
  obtain ⟨a,two⟩ := total e e
  obtain ⟨b,three⟩ := total a e
  obtain ⟨c,six⟩ := total b b
  obtain ⟨_,s⟩ := hs_sign_total w sign c
  exact ⟨_,(scalar_tensor w base (fun z => live ((hs_zero w base).mp z)) two three six).mpr s⟩

#print axioms RicciTensor
#print axioms ScalarTensor
#print axioms ricci_image
#print axioms ricci_contract
#print axioms ricci_tensor
#print axioms scalar_contract
#print axioms scalar_tensor
#print axioms scalar_regular
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
