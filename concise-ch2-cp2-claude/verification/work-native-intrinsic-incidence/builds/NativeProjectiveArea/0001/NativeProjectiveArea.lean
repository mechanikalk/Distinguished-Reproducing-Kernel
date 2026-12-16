import NativeShearTangent
import NativeIncidenceVolume

/-! Incidence stretch computes the inverse of the unique tangent
specified by exact finite differences. Its oriented area is determined
before evaluating the resulting scalar as a polynomial. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 2000000
namespace Concise.NativeShear
open NativeCompletedScalarAlgebra NativeSelection
open NativeIncidencePlane (ChartMap Origin AddPoint Reciprocal)
open NativeIncidenceDiagram (Stretch Volume SignedVolume stretch_iff area_iff)

def wedge (x y : Vec 2) : Scalar := x 0*y 1-x 1*y 0
def det (S : Vec 2 → Vec 2) : Scalar := wedge (S anchor) (S (transverse 1))

variable {X : Type} {Q : X → X → Prop} (C : ChartMap Q)

theorem stretch_invTangent (x y w : Vec 2) (z : X) :
    Stretch Q C.E C.F (C.xy (x 0) (x 1)) (C.xy (y 0) (y 1)) (C.xy (w 0) (w 1)) z ↔
      z=C.xy (invTangent x y w 0) (invTangent x y w 1) := by
  rw [stretch_iff,invTangent,invTangent,base,overlap_two,overlap_two]

theorem volume_invTangent (x y : Vec 2) (z : X) :
    Volume Q C.E C.F (C.xy (x 0) (x 1)) (C.xy (y 0) (y 1)) z ↔
      z=C.axisPoint (det (invTangent x y)) := by
  have he (p : X) : Stretch Q C.E C.F (C.xy (x 0) (x 1)) (C.xy (y 0) (y 1)) C.E p ↔
      p=C.xy (invTangent x y anchor 0) (invTangent x y anchor 1) :=
    stretch_invTangent C x y anchor p
  have hf (q : X) : Stretch Q C.E C.F (C.xy (x 0) (x 1)) (C.xy (y 0) (y 1)) C.F q ↔
      q=C.xy (invTangent x y (transverse 1) 0) (invTangent x y (transverse 1) 1) :=
    stretch_invTangent C x y (transverse 1) q
  simp only [Volume,he,hf,exists_eq_left]
  exact area_iff C _ _ _ _ z

section Inverse
variable (x y : Vec 2) (h : base x y≠0) (T S : Vec 2 → Vec 2)
    (hd : ∀ w, T (add w w)=add (T w) (T w))
    (he : ∀ w, base (add x w) y≠0 →
      sub (proj (add x w) y) (proj x y)=smul (base x y*(base (add x w) y)⁻¹) (T w))
    (hl : ∀ w, S (T w)=w)
include h hd he hl

theorem inverse_unique : S=invTangent x y := by
  rw [tangent_unique x y h T hd he] at hl
  funext w
  exact (congrArg S (tangent_invTangent x y w h).symm).trans (hl (invTangent x y w))

theorem volume_unique (z : X) :
    Volume Q C.E C.F (C.xy (x 0) (x 1)) (C.xy (y 0) (y 1)) z ↔ z=C.axisPoint (det S) := by
  rw [inverse_unique x y h T S hd he hl]
  exact volume_invTangent C x y z

end Inverse

/-- An arbitrary linear map scales oriented area by its determinant. -/
theorem wedge_image (S : Vec 2 → Vec 2)
    (ha : ∀ p q, S (add p q)=add (S p) (S q))
    (hs : ∀ a p, S (smul a p)=smul a (S p)) (p q : Vec 2) :
    wedge (S p) (S q)=det S*wedge p q := by
  have columns (w : Vec 2) : S w=add (smul (w 0) (S anchor)) (smul (w 1) (S (transverse 1))) := by
    have hw : add (smul (w 0) anchor) (smul (w 1) (transverse 1))=w := by
      apply vec_ext
      · change w 0*1+w 1*0=w 0
        grind only
      · change w 0*0+w 1*1=w 1
        grind only
    rw [← hs,← hs,← ha,hw]
  rw [columns p,columns q]
  simp only [det,wedge,add,smul]
  grind only

theorem det_product (x y : Vec 2) (h : base x y≠0) :
    det (tangent x y)*det (invTangent x y)=1 := by
  have ht := wedge_image (tangent x y) (tangent_add x y) (tangent_smul x y)
    (invTangent x y anchor) (invTangent x y (transverse 1))
  rw [tangent_invTangent x y _ h,tangent_invTangent x y _ h] at ht
  exact ht.symm.trans (show wedge anchor (transverse 1)=1 by
    change (1 : Scalar)*1-0*0=1
    grind only)

theorem det_reciprocal (x y : Vec 2) (h : base x y≠0) :
    det (tangent x y)=(det (invTangent x y))⁻¹ := by
  have he := det_product x y h
  have hn : det (invTangent x y)≠0 := by grind only
  have hi := Lean.Grind.Field.mul_inv_cancel hn
  grind only

/-- On the other sign, the incidence construction measures the
tangent at the opposite point wherever that map is defined. -/
theorem signed_tangent (x y : Vec 2) (h : base (smul (-1) x) y≠0) (z : X) :
    SignedVolume Q C.E C.F false (C.xy (x 0) (x 1)) (C.xy (y 0) (y 1)) z ↔
      z=C.axisPoint (det (tangent (smul (-1) x) y)) := by
  let n := smul (-1) x
  have hop (w : X) : AddPoint Q C.E C.F (C.xy (x 0) (x 1)) w (C.axisPoint 0) ↔
      w=C.xy (n 0) (n 1) := by
    obtain ⟨p,q,rfl⟩ := C.exists_xy w
    rw [C.addPoint,ChartMap.axisPoint,C.xy_iff,C.xy_iff]
    unfold n smul
    grind only
  change (∃ o, Origin Q o ∧ ∃ w, AddPoint Q C.E C.F (C.xy (x 0) (x 1)) w o ∧
    ∃ d, Volume Q C.E C.F w (C.xy (y 0) (y 1)) d ∧ Reciprocal Q C.E C.F d z) ↔ _
  rw [det_reciprocal _ _ h]
  simp only [C.origin,exists_eq_left,hop,volume_invTangent C n y,C.reciprocal,n]

/-- Evaluate the area on arbitrary columns, including singular bases. -/
theorem wedge_invTangent (x y p q : Vec 2) :
    wedge (invTangent x y p) (invTangent x y q)=(base x y)^3*wedge p q := by
  have hb : base x y=1+(x 0*star (y 0)+x 1*star (y 1)) := congrArg (1+·) (overlap_two x y)
  rw [wedge,invTangent,invTangent,invTangent,invTangent,overlap_two,overlap_two,wedge]
  grind only

theorem det_invTangent (x y : Vec 2) : det (invTangent x y)=(base x y)^3 := by
  rw [det,wedge_invTangent]
  change _*((1 : Scalar)*1-0*0)=_
  grind only

theorem det_tangent (x y : Vec 2) (h : base x y≠0) :
    det (tangent x y)=((base x y)^3)⁻¹ := by
  rw [det_reciprocal _ _ h,det_invTangent]

#print axioms stretch_invTangent
#print axioms volume_unique
#print axioms det_reciprocal
#print axioms signed_tangent
#print axioms det_tangent
end Concise.NativeShear
