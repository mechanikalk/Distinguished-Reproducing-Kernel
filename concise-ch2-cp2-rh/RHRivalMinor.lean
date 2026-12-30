import RHRivalSum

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

theorem rival_diff :
    IntrinsicSum Double.rel (scale b p) z (scale a p) ↔ z = scale (a + -b) p := by
  have sub (x z : Vec F) : add (scale (-𝟙) x) (add x z) = z := by
    rcases z with ⟨⟨e,f⟩,g,h⟩
    apply veq <;> apply pair_eq <;> fring [Double.add,ad,scale,sm]
  have eq : scale a p = add (scale b p) (scale (a + -b) p) := by
    apply veq <;> apply pair_eq <;> fring [Double.add,ad,scale,sm]
  refine ⟨fun s => ?_, fun h => rival_sum.mpr (h.symm ▸ eq)⟩
  have h := (rival_sum.mp s).symm.trans eq
  exact (sub _ _).symm.trans ((congrArg (add (scale (-𝟙) (scale b p))) h).trans (sub _ _))

theorem rival_minor :
    ContactMinor Double.rel u v k l p z ↔ z = scale ((h4 u k * h4 v l) + -(h4 u l * h4 v k)) p := by
  constructor
  · rintro ⟨r,s,t,h,pr,rs,pt,th,sum⟩
    have se := (rival_product.mp rs).trans
      ((congrArg (scale (h4 u k)) (rival_product.mp pr)).trans (scale_mul _ _ _))
    have he := (rival_product.mp th).trans
      ((congrArg (scale (h4 u l)) (rival_product.mp pt)).trans (scale_mul _ _ _))
    rw [se,he] at sum
    exact rival_diff.mp sum
  intro eq
  exact ⟨_,_,_,_,rival_product.mpr rfl,rival_product.mpr (scale_mul _ _ _).symm,
    rival_product.mpr rfl,rival_product.mpr (scale_mul _ _ _).symm,rival_diff.mpr eq⟩

theorem rival_column :
    ContactColumn Double.rel x y u i ↔ i = scale (𝟙 + h4 x y) (add u (scale (h4 u y) x)) := by
  have eq (t : Vec F) : scale (𝟙 + h4 x y) t = add t (scale (h4 x y) t) := by
    apply veq <;> apply pair_eq <;> fring [Double.add,ad,scale,sm]
  constructor
  · rintro ⟨a,b,c,ua,ab,bc,ci⟩
    rw [rival_sum.mp ci,rival_product.mp bc,rival_sum.mp ab,rival_product.mp ua,eq]
  intro h
  exact ⟨_,_,_,rival_product.mpr rfl,rival_sum.mpr rfl,rival_product.mpr rfl,
    rival_sum.mpr (h.trans (eq _))⟩

theorem rival_blank (a : F) : scale a zero4 = zero4 := by
  apply veq <;> apply pair_eq <;> fring [zero4,po,scale,sm]

theorem rival_cancel (na : a ≠ 𝟘) (p : Vec F) : scale (Fld.inv a) (scale a p) = p := by
  rw [scale_mul,mulC (Fld.inv a) a,mulI na,scale_one]

theorem rival_nonzero (na : a ≠ 𝟘) (np : p ≠ zero4) : scale a p ≠ zero4 := by
  intro eq
  apply np
  exact (rival_cancel na p).symm.trans ((congrArg (scale (Fld.inv a)) eq).trans (rival_blank _))

#print axioms rival_diff
#print axioms rival_minor
#print axioms rival_column
#print axioms rival_blank
#print axioms rival_cancel
#print axioms rival_nonzero
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
