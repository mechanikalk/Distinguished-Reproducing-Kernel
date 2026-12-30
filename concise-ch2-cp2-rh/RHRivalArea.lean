import RHRivalMinor
import RHRivalTransport

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

open Concise.ClaudeModel Concise.ClaudeModel.Fld
open Double

variable {F : Type} [Fld F]
variable {x y z i j k l m n u v p q r s t : Vec F} {a b c d : F}

theorem rival_read_test (ui : ContactColumn Double.rel x y u i)
    (vj : ContactColumn Double.rel x y v j) (k l : Vec F) :
    testMinor h4 i j k l = testMinor (testColumn h4 x y) u v k l := by
  unfold testMinor testColumn
  rw [rival_column.mp ui,rival_column.mp vj]
  repeat rw [h4_scale]
  repeat rw [h4_add]
  repeat rw [h4_scale]

/-- The two scalar formulas for a test really are the two contact
    operations on this example, including at singular cells. -/
theorem rival_area :
    ContactArea (ContactLevel Double.rel) x y p z ↔ ∃ u v k l,
      testMinor h4 u v k l ≠ 𝟘 ∧ scale (testMinor h4 u v k l) z =
        scale (testMinor (testColumn h4 x y) u v k l) p := by
  have loop := rival_loop (Q:=Double.rel (F:=F)) ⟨e4,Double.loop⟩
  apply (rival_area_same Double.symmetric (fun i j => (loop i j).symm) x y p z).symm.trans
  constructor
  · rintro ⟨u,v,k,l,i,j,r,s,ui,vj,rs,⟨a,sa⟩,t,zt,pt⟩
    refine ⟨u,v,k,l,?_,?_⟩
    · intro m
      have eq : s = scale (testMinor h4 u v k l) r := rival_minor.mp rs
      rw [m,scale_zero] at eq
      exact Double.origin.mpr eq a sa
    rw [← rival_read_test ui vj]
    exact (rival_minor.mp zt).symm.trans (rival_minor.mp pt)
  rintro ⟨u,v,k,l,live,eq⟩
  have ui : ContactColumn Double.rel x y u (scale (𝟙 + h4 x y) (add u (scale (h4 u y) x))) :=
    rival_column.mpr rfl
  have vj : ContactColumn Double.rel x y v (scale (𝟙 + h4 x y) (add v (scale (h4 v y) x))) :=
    rival_column.mpr rfl
  rw [← rival_read_test ui vj] at eq
  exact ⟨u,v,k,l,_,_,e4,scale (testMinor h4 u v k l) e4,ui,vj,rival_minor.mpr rfl,
    Double.exists_contact (rival_nonzero live Double.unit_live),_,rival_minor.mpr rfl,
    rival_minor.mpr eq⟩

theorem rival_live :
    testMinor h4 (e4 : Vec F) f4 e4 f4 ≠ 𝟘 := by
  have eq : testMinor h4 (e4 : Vec F) f4 e4 f4 = 𝟙 := by
    unfold testMinor
    rw [show h4 (e4 : Vec F) e4 = 𝟙 from Double.loop,
      show h4 (f4 : Vec F) f4 = 𝟙 from Double.transverse,Double.orthogonal]
    fring
  exact fun h => Fld.one_ne_zero (eq.symm.trans h)

theorem rival_answer {a : F} (live : testMinor h4 u v k l ≠ 𝟘)
    (eq : testMinor (testColumn h4 x y) u v k l = a * testMinor h4 u v k l) (p : Vec F) :
    ContactArea (ContactLevel Double.rel) x y p (scale a p) := by
  apply rival_area.mpr
  refine ⟨u,v,k,l,live,?_⟩
  rw [scale_mul,eq,mulC a]

theorem rival_cube (x y p : Vec F) :
    ContactArea (ContactLevel Double.rel) x y p
      (scale (((𝟙 + h4 x y) * (𝟙 + h4 x y)) * (𝟙 + h4 x y)) p) := by
  obtain ⟨_,_,_,_,n,h⟩ := rival_witness rival_live x y
  exact rival_answer n h p

#print axioms rival_read_test
#print axioms rival_area
#print axioms rival_live
#print axioms rival_answer
#print axioms rival_cube
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
