import RHBareClosure
import RHCancelClosure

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

/-- Evaluating the raw contact product on two copies of the plane
    produces the actual scalar action, even at a zero pairing. -/
theorem rival_product :
    ContactProduct Double.rel x y p z ↔ z = scale (h4 x y) p := by
  have hit (t : Vec F) : Double.rel (scale (h4 x y) p) t ↔
      ∃ H G u v, Contact.Paired Double.rel H G ∧ H u x ∧ H p v ∧ Double.rel u y ∧ Double.rel v t := by
    constructor
    · intro h
      have na : h4 x y ≠ 𝟘 := by
        intro z0
        rw [z0,scale_zero] at h
        exact Double.origin.mpr rfl _ h
      refine ⟨_,_,scale (Fld.inv (h4 x y)) x,scale (h4 x y) p,paired_scale na,?_,rfl,?_,h⟩
      · change x = scale (h4 x y) (scale (Fld.inv (h4 x y)) x)
        rw [scale_mul,mulI na,scale_one]
      unfold Double.rel
      rw [h4_scale,mulC,mulI na]
    rintro ⟨_,_,u,v,pair,ux,pv,uy,vt⟩
    obtain ⟨a,act⟩ := paired_scalar pair
    have coeff : h4 x y = a := by
      rw [act _ _ ux,h4_scale,show h4 u y = 𝟙 from uy,mul1]
    rw [coeff,← act _ _ pv]
    exact vt
  apply Iff.trans _ Double.row_iff
  exact ⟨fun all t => (all t).trans (hit t).symm,fun row t => (row t).trans (hit t)⟩

/-- Vector addition gives one valid sum on the four-coordinate table. -/
theorem rival_add (x y : Vec F) : IntrinsicSum Double.rel x y (add x y) := by
  refine ⟨fun x y z => z = add x y,⟨fun _ _ => ⟨_,rfl⟩,?_,?_⟩,rfl⟩
  · intro o blank x
    have zo := Double.origin.mp blank
    cases zo
    change x = add zero4 x ∧ x = add x zero4
    rcases x with ⟨⟨a,b⟩,c,d⟩
    constructor <;> apply veq <;> apply pair_eq <;> fring [Double.add,ad,zero4,po]
  intro k x u y v z t live xu yv xyz uvt
  have nk := fun h => live (Double.origin.mpr h)
  cases xyz
  cases uvt
  apply (same_h4 nk).mpr
  rw [h4_add,h4_add,(same_h4 nk).mp xu,(same_h4 nk).mp yv]

#print axioms rival_product
#print axioms rival_add
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
