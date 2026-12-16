import OrderDrawPlane
import OrderFloor

/- Read both signed coordinates and their common denominator in
   the incidence plane. The same denominator determines the ball. -/
set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.FieldModel
open ClaudeModel ClaudeModel.Fld
open NativeIncidencePlane (Origin Radial Plus Times Inverse Opposite)
open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidenceDiagram.LocalBook.Profile.Continuity
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Fibres
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
namespace Mesh

open NativeIncidencePlane (Numeral)
open NativeIncidenceDiagram (GaussianCode PointEncoded IntegerReading)
variable {F : Type} [Fld F]


theorem draw_plus (fix : ∀ x : F, x†=x) (a b : F) :
    letI := Cplx.field fix
    ∀ P : Pt (Cplx F) → Pt (Cplx F) → Prop, Equivalent Q P →
      Plus P pe pf (Cplx.ofReal a,𝟘) (Cplx.ofReal b,𝟘) (Cplx.ofReal (a+b),𝟘) := by
  letI := Cplx.field fix
  intro P eq
  have add := ray_plus eq (Cplx.ofReal a) (Cplx.ofReal b)
  have h : Cplx.ofReal a + Cplx.ofReal b = Cplx.ofReal (a+b) := Cplx.ext rfl (add0 𝟘)
  rw [h] at add
  exact add

theorem draw_count (fix : ∀ x : F, x†=x) (n : Nat) :
    letI := Cplx.field fix
    ∀ P : Pt (Cplx F) → Pt (Cplx F) → Prop, Equivalent Q P →
      Numeral P pe pf n (Cplx.ofReal (count F n),𝟘) := by
  letI := Cplx.field fix
  intro P eq
  induction n with
  | zero => exact (move_tests (model_tests (Cplx F)) eq).1.geometry.spine.origin
  | succ n ih => exact ⟨_,ih,draw_plus fix (count F n) 𝟙 P eq⟩

theorem draw_signed (fix : ∀ x : F, x†=x) (k : Int) :
    letI := Cplx.field fix
    ∀ P : Pt (Cplx F) → Pt (Cplx F) → Prop, Equivalent Q P →
      IntegerReading P pe pf k (Cplx.ofReal (signed F k),𝟘) := by
  letI := Cplx.field fix
  intro P eq
  cases k with
  | ofNat n => exact draw_count fix n P eq
  | negSucc n =>
    have add := draw_plus fix (count F n.succ) (-(count F n.succ)) P eq
    rw [addN] at add
    have p := (move_tests (model_tests (Cplx F)) eq).1.geometry.spine
    exact ⟨_,draw_count fix n.succ P eq,po,p.origin,add⟩

theorem draw_scalar (fix : ∀ x : F, x†=x) (d u v : F) :
    letI := Cplx.field fix
    Cplx.ofReal d * Cplx.mk u v = Cplx.mk (d*u) (d*v) := by
  change Cplx.times (Cplx.ofReal d) (Cplx.mk u v) = Cplx.mk (d*u) (d*v)
  apply Cplx.ext <;> dsimp only [Cplx.times,Cplx.ofReal] <;> fring

theorem draw_gaussian (fix : ∀ x : F, x†=x)
    {j k : Int} {n : Nat} {u v : F}
    (hu : count F (n+1) * u = signed F j)
    (hv : count F (n+1) * v = signed F k) :
    letI := Cplx.field fix
    ∀ P : Pt (Cplx F) → Pt (Cplx F) → Prop, Equivalent Q P →
    Basis.Basic P pe pf (Cplx.i F,𝟘) →
      PointEncoded P pe pf (Cplx.i F,𝟘) ⟨j,k,n⟩ (Cplx.mk u v,𝟘) := by
  letI := Cplx.field fix
  intro P eq h
  have combine (a b : F) :
      Cplx.ofReal a + Cplx.i F * Cplx.ofReal b = Cplx.mk a b := by
    change Cplx.plus (Cplx.ofReal a) (Cplx.times (Cplx.i F) (Cplx.ofReal b)) = Cplx.mk a b
    apply Cplx.ext <;> dsimp only [Cplx.plus,Cplx.i,Cplx.times,Cplx.ofReal] <;> fring
  have prod := ray_times eq (Cplx.ofReal (count F (n+1))) (Cplx.mk u v)
  rw [draw_scalar fix,hu,hv,← combine (signed F j) (signed F k)] at prod
  exact Basis.complete h ⟨_,_,_,_,_,draw_signed fix j P eq,draw_signed fix k P eq,
    draw_count fix (n+1) P eq,ray_times eq (Cplx.i F) (Cplx.ofReal (signed F k)),
    ray_plus eq _ _,prod⟩

theorem draw_radius (fix : ∀ x : F, x†=x) (n : Nat) :
    letI := Cplx.field fix
    ∀ P : Pt (Cplx F) → Pt (Cplx F) → Prop, Equivalent Q P →
      Radius P pe (Cplx.ofReal (count F n),𝟘) (Cplx.ofReal (Fld.inv (count F (n+1))),𝟘) := by
  letI := Cplx.field fix
  intro P eq
  have p := (move_tests (model_tests (Cplx F)) eq).1.geometry.spine
  let d := count F (n+1)
  have prod := ray_times eq (Cplx.ofReal d) (Cplx.mk (Fld.inv d) 𝟘)
  rw [draw_scalar fix,mulI (count_ne fix n),mul_zero] at prod
  exact ⟨_,(p.incidence.projective_plus p.moves _ _ _).mpr
    (draw_plus fix (count F n) 𝟙 P eq),(p.incidence.projective_times p.moves _ _ _).mpr prod⟩

#print axioms draw_plus
#print axioms draw_count
#print axioms draw_signed
#print axioms draw_scalar
#print axioms draw_gaussian
#print axioms draw_radius
end Mesh
end Concise.FieldModel
