import OPFaceSeparate

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- If every common Gaussian divisor is a unit, the two factors
    generate the unit together. Cancelling g leaves h in the quotient. -/
theorem op_face_pair (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hg : Gaussian Q e o i g) (hh : Gaussian Q e o i h)
    (separate : ∀ c, Gaussian Q e o i c → Divides Q e o i c g → Divides Q e o i c h →
      LatticeUnit Q e o i c)
    (gu : Divides Q e o i g u) (hu : Divides Q e o i h u) (gh : am_mul Q e o g h v) :
    Divides Q e o i v u := by
  obtain ⟨c,hc,cg,ch,gen⟩ := row_euclidean_generator w hi hg hh
  obtain ⟨_,d,hd,cd⟩ := separate c hc cg ch
  have unit : ∀ S, LinearSet Q e o i S → S h → S g → S e :=
    fun S lin sh sg => lin.2 hd (gen S lin sg sh) (am_reverse w cd)
  obtain ⟨x,hx,gx⟩ := gu
  obtain ⟨y,hy,hy'⟩ := generator_cancel w hi unit hx gx hu
  exact ⟨y,hy,am_compose w gh hy' gx⟩

#print axioms op_face_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
