import EscapeNum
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
namespace Escape

section Formula
variable {F : Type} [Fld F] {P : Pt F → Pt F → Prop} {x y z : Pt F}
theorem ball_add (eq : Equivalent Q P) (h : Projective.plus P pe x y z) :
    z.1 = x.1 + y.1 := by
  have p := (model_tests F).1.geometry.spine
  have a := (eq.plus _ _ _ _).mpr h
  obtain ⟨b,rfl⟩ := (model_axis_iff x).mp a.1
  obtain ⟨c,rfl⟩ := (model_axis_iff y).mp a.2.1
  exact congrArg Prod.fst ((model_plus_iff b c z).mp
    ((p.incidence.projective_plus p.moves _ _ _).mp a))

theorem ball_mul (eq : Equivalent Q P) (h : Projective.times P pe x y z) :
    z.1 = x.1 * y.1 := by
  have p := (model_tests F).1.geometry.spine
  have a := (eq.times _ _ _ _).mpr h
  obtain ⟨b,rfl⟩ := (model_axis_iff x).mp a.1
  obtain ⟨c,rfl⟩ := (model_axis_iff y).mp a.2.1
  exact congrArg Prod.fst ((model_times_iff b c z).mp
    ((p.incidence.projective_times p.moves _ _ _).mp a))

theorem ball_norm_formula (eq : Equivalent Q P) (h : Flow.SquareNorm P pe x z) :
    z.1 = x.1*x.1† := by
  obtain ⟨t,star,mul⟩ := h
  have p := (model_tests F).1.geometry.spine
  have a := (conjugate_iff p (model_tests F).1.geometry.anchor).mp
    ((projective_star_iff p).mp ((eq.star _ _ _).mpr star))
  obtain ⟨b,rfl⟩ := (model_axis_iff x).mp a.radial
  obtain rfl := (model_adjoint_iff b t).mp a
  have prod : z.1 = b† * b := ball_mul eq mul
  exact prod.trans (mulC b† b)
end Formula

variable {P : Pt Extension → Pt Extension → Prop} {x y z : Pt Extension}

theorem ball_norm (eq : Equivalent Q P) (h : Flow.SquareNorm P pe x z) :
    z.1.re = x.1.re*x.1.re + x.1.im*x.1.im := by
  have conj : x.1*x.1† = Cplx.ofReal (x.1.re*x.1.re + x.1.im*x.1.im) := Cplx.norm_eq x.1
  exact congrArg Cplx.re ((ball_norm_formula eq h).trans conj)

theorem ball_gap (eq : Equivalent Q P) {r : Ground} (sq : ∃ t : Ground, t*t=r)
    (h : Flow.Ball P pe x y (realPt r)) :
    ∃ w : Ground, (x.1.re + -y.1.re)*(x.1.re + -y.1.re) +
      (x.1.im + -y.1.im)*(x.1.im + -y.1.im) + w*w = r := by
  rcases h with rfl|⟨d,a,v,b,sub,na,nb,add⟩
  · obtain ⟨t,prod⟩ := sq
    exact ⟨t,Eq.trans (by fring) prod⟩
  have diff : x.1 = y.1 + d.1 := ball_add eq sub
  have re : x.1.re = y.1.re + d.1.re := congrArg Cplx.re diff
  have im : x.1.im = y.1.im + d.1.im := congrArg Cplx.im diff
  have sum : r = a.1.re + b.1.re := congrArg Cplx.re (ball_add eq add)
  obtain ⟨t,prod⟩ := Cplx.norm_as_square fixed v.1
  refine ⟨t,?_⟩
  rw [re,im,sum,ball_norm eq na,ball_norm eq nb,prod]
  fring [Cplx.norm]

theorem ball_radial_right (h : Flow.Ball P pe x y z) (rx : Radial P pe x) :
    Radial P pe y := by
  rcases h with rfl|⟨_,_,_,_,sub,_⟩
  · exact rx
  exact sub.1

theorem meeting_unit (eq : Equivalent Q P) (hit : Intersects P pe (Basis.Still P pe pe) x)
    (re : x.1.re = 𝟙) (im : x.1.im = 𝟘) : x=pe := by
  have m : Mark P pe po := .zero ((eq.origin _).mp (origin_iff'.mpr rfl))
  obtain ⟨_,_,_,b,c⟩ := hit po m pe ⟨m,rfl⟩
  have rx := ball_radial_right c (ball_radial_right b (.inl rfl))
  obtain ⟨a,rfl⟩ := (model_axis_iff x).mp ((eq.radial _ _).mpr rx)
  exact pair_eq (Cplx.ext re im) rfl

#print axioms ball_add
#print axioms ball_mul
#print axioms ball_norm_formula
#print axioms ball_norm
#print axioms ball_gap
#print axioms ball_radial_right
#print axioms meeting_unit
end Escape
end Concise.FieldModel
