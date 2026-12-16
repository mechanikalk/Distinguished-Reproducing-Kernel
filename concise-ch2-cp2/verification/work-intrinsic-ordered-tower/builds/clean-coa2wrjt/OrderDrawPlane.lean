import FiniteEntry

/- A field approximation gives a witness in the incidence ball.
   The unused squared distance is realized by another axial norm. -/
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

section
variable {P : Pt F → Pt F → Prop} (eq : Equivalent Q P)
include eq

theorem ray_plus (a b : F) : Plus P pe pf (a,𝟘) (b,𝟘) (a+b,𝟘) :=
  (gap_plus (model_tests F) eq _ _ _).mp (model_plus a b)

theorem ray_times (a b : F) : Times P pe pf (a,𝟘) (b,𝟘) (a*b,𝟘) :=
  (gap_times (model_tests F) eq _ _ _).mp (model_times a b)

theorem ray_norm (a : F) : Flow.SquareNorm P pe (a,𝟘) (a*a†,𝟘) := by
  have d := model_tests F
  have h := (move_tests d eq).1.geometry
  have p := h.spine
  have star := (projective_star_iff p).mpr (adjoint_conjugate p h.anchor
    ((gap_adjoint d eq _ _).mp (model_adjoint a)))
  have prod := ray_times eq a† a
  rw [mulC a† a] at prod
  exact ⟨_,star,(p.incidence.projective_times p.moves _ _ _).mpr prod⟩

theorem ray_ball (u x w r : F)
    (slack : (u + -x)*(u + -x)† + w*w† = r) :
    Flow.Ball P pe (u,𝟘) (x,𝟘) (r,𝟘) := by
  have p := (move_tests (model_tests F) eq).1.geometry.spine
  have plus := p.incidence.projective_plus p.moves
  have sub := ray_plus eq x (u + -x)
  rw [add_left_comm x u,addN,add0] at sub
  have add := ray_plus eq ((u + -x)*(u + -x)†) (w*w†)
  rw [slack] at add
  exact .inr ⟨_,_,_,_,(plus _ _ _).mpr sub,ray_norm eq _,ray_norm eq _,(plus _ _ _).mpr add⟩

theorem ray_generator (i : F) (sq : i*i = -𝟙) (star : i† = -i) :
    Generator P pe (i,𝟘) := by
  have d := model_tests F
  have h := (move_tests d eq).1.geometry
  have prod := ray_times eq i i†
  have sum := ray_plus eq i i†
  rw [show i*i†=𝟙 by rw [star,mul_neg,sq,neg_neg]] at prod
  rw [show i+i†=𝟘 by rw [star,addN]] at sum
  exact phase_generator h.spine h.anchor
    ⟨(i†,𝟘),(gap_adjoint d eq _ _).mp (model_adjoint i),prod,sum⟩

end

theorem pair_ball (fix : ∀ x : F, x†=x) (u v x y w r : F)
    (gap : w*w = r + -((u + -x)*(u + -x) + (v + -y)*(v + -y))) :
    letI := Cplx.field fix
    ∀ P : Pt (Cplx F) → Pt (Cplx F) → Prop, Equivalent Q P →
      Flow.Ball P pe (Cplx.mk u v,𝟘) (Cplx.mk x y,𝟘) (Cplx.ofReal r,𝟘) := by
  letI := Cplx.field fix
  intro P eq
  apply ray_ball eq _ _ (Cplx.ofReal w)
  have cn (z : Cplx F) : z*z† = Cplx.ofReal (Cplx.norm z) := Cplx.norm_eq z
  rw [cn,cn]
  apply Cplx.ext
  · change (u + -x)*(u + -x) + (v + -y)*(v + -y) + (w*w + (𝟘:F)*𝟘) = r
    rw [gap]
    fring
  exact add0 𝟘

#print axioms ray_plus
#print axioms ray_times
#print axioms ray_norm
#print axioms ray_ball
#print axioms ray_generator
#print axioms pair_ball
end Mesh
end Concise.FieldModel
