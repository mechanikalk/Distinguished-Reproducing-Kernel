import NativeDiagramArea

/-! Signed values by the change in oriented area under a projective
tangent map. The graph uses no exponent parameter. -/
set_option genInjectivity false
set_option maxHeartbeats 3000000
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane NativeCompletedScalarAlgebra
variable {X : Type} {Q : X → X → Prop}

def Volume (Q : X → X → Prop) (e f x y z : X) :=
  ∃ p, Stretch Q e f x y e p ∧ ∃ q, Stretch Q e f x y f q ∧ Area Q e f p q z

def SignedVolume (Q : X → X → Prop) (e f : X) (sign : Bool) (x y z : X) :=
  if sign then Volume Q e f x y z else
    ∃ o, Origin Q o ∧ ∃ w, AddPoint Q e f x w o ∧ ∃ d, Volume Q e f w y d ∧ Reciprocal Q e f d z

theorem area_factor (a b u v : Scalar) :
    let r := 1+(a*u+b*v)
    (r*(1+a*u))*(r*(1+b*v))-(r*(a*v))*(r*(b*u))=r^3 := by
  intro r
  calc
    _ = r*r*((1+a*u)*(1+b*v)-a*v*(b*u)) := by grind only
    _ = r*r*r := by unfold r; grind only
    _ = _ := by grind only

variable (C : ChartMap Q)

theorem volume_iff (a b c d : Scalar) (z : X) :
    Volume Q C.E C.F (C.xy a b) (C.xy c d) z ↔
      z=C.axisPoint ((1+(a*star c+b*star d))^3) := by
  let r := 1+(a*star c+b*star d)
  have he (p : X) : Stretch Q C.E C.F (C.xy a b) (C.xy c d) C.E p ↔
      p=C.xy (r*(1+a*star c)) (r*(b*star c)) := by
    change Stretch Q C.E C.F (C.xy a b) (C.xy c d) (C.xy 1 0) p ↔ _
    rw [stretch_iff]
    rw [show 1*star c+0*star d=star c by grind only,
      show 0+b*star c=b*star c by grind only]
  have hf (q : X) : Stretch Q C.E C.F (C.xy a b) (C.xy c d) C.F q ↔
      q=C.xy (r*(a*star d)) (r*(1+b*star d)) := by
    change Stretch Q C.E C.F (C.xy a b) (C.xy c d) (C.xy 0 1) q ↔ _
    rw [stretch_iff]
    rw [show 0*star c+1*star d=star d by grind only,
      show 0+a*star d=a*star d by grind only]
  simp only [Volume,he,hf,exists_eq_left,area_iff]
  rw [show r*(1+a*star c)*(r*(1+b*star d))-r*(b*star c)*(r*(a*star d))=r^3 by
    have h := area_factor a b (star c) (star d)
    unfold r
    dsimp only at h
    grind only]

theorem signed_iff (face : Bool) (a b c d : Scalar) (z : X) :
    SignedVolume Q C.E C.F face (C.xy a b) (C.xy c d) z ↔
      z=C.axisPoint (NativeSelection.profile face 3 (a*star c+b*star d)) := by
  cases face with
  | true => exact volume_iff C a b c d z
  | false =>
    change (∃ o, Origin Q o ∧ ∃ w, AddPoint Q C.E C.F (C.xy a b) w o ∧ ∃ h,
      Volume Q C.E C.F w (C.xy c d) h ∧ Reciprocal Q C.E C.F h z) ↔
      z=C.axisPoint (((1-(a*star c+b*star d))^3)⁻¹)
    have hop (w : X) : AddPoint Q C.E C.F (C.xy a b) w (C.axisPoint 0) ↔ w=C.xy (-a) (-b) := by
      obtain ⟨p,q,rfl⟩ := C.exists_xy w
      rw [C.addPoint,ChartMap.axisPoint,C.xy_iff,C.xy_iff]
      grind only
    simp only [C.origin,exists_eq_left,hop,volume_iff,C.reciprocal]
    rw [show 1+((-a)*star c+(-b)*star d)=1-(a*star c+b*star d) by grind only]

theorem same_kernel (face : Bool) (x y z : X) :
    SignedVolume Q C.E C.F face x y z ↔ KernelGraph Q C.E C.F face x y z := by
  obtain ⟨a,b,rfl⟩ := C.exists_xy x
  obtain ⟨c,d,rfl⟩ := C.exists_xy y
  exact (signed_iff C _ _ _ _ _ _).trans (C.kernel_graph _ _ _ _ _ _).symm

#print axioms Volume
#print axioms SignedVolume
#print axioms volume_iff
end Concise.NativeIncidenceDiagram
