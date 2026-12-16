import SignedFieldGap

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial)

open Concise.ClaudeModel Concise.ClaudeModel.Fld
variable {F : Type} [Fld F]
variable {x y k : Pt F} {H G : Pt F → Pt F → Prop}

open Concise.ContactInput (edgeReturn)

/-- A real scalar has a square root in the complexification precisely
    when it or its negative has a square root on the fixed line. -/
theorem hs_real_square_iff (a : F) :
    (∃ b : Cplx F, Cplx.times b b = Cplx.ofReal a) ↔
      (∃ r : F, r*r = a) ∨ (∃ s : F, s*s = -a) := by
  constructor
  · rintro ⟨⟨r,s⟩,sq⟩
    have re : r*r + -(s*s) = a := congrArg Cplx.re sq
    have im : r*s + s*r = 𝟘 := congrArg Cplx.im sq
    rcases Fld.dec r 𝟘 with rz|rn
    · cases rz
      have eq : -(s*s) = a := (show -(s*s) = 𝟘*𝟘 + -(s*s) by fring).trans re
      exact .inr ⟨s,(show s*s = - -(s*s) by fring).trans (congrArg Neg.neg eq)⟩
    rcases Fld.dec s 𝟘 with sz|sn
    · cases sz
      exact .inl ⟨r,(show r*r = r*r + -(𝟘*𝟘) by fring).trans re⟩
    have two : (𝟙 : F) + 𝟙 ≠ 𝟘 := fun z => one_ne_neg_one (Fld.neg_unique z)
    exact (ClaudeModel.mul_ne two (ClaudeModel.mul_ne rn sn)
      ((show (𝟙+𝟙)*(r*s) = r*s + s*r by fring).trans im)).elim
  rintro (⟨r,rr⟩|⟨s,ss⟩)
  · refine ⟨⟨r,𝟘⟩,Cplx.ext ?_ ?_⟩
    · change r*r + -(𝟘*𝟘) = a
      exact (show r*r + -(𝟘*𝟘) = r*r by fring).trans rr
    change r*𝟘 + 𝟘*r = 𝟘
    fring
  refine ⟨⟨𝟘,s⟩,Cplx.ext ?_ ?_⟩
  · change 𝟘*𝟘 + -(s*s) = a
    exact (congrArg (fun t : F => 𝟘*𝟘 + -t) ss).trans (by fring)
  change 𝟘*s + s*𝟘 = 𝟘
  fring

/-- Squaring the translated point removes the unknown direction.
    The multiplier on the right belongs to the fixed line. -/
theorem hs_translate_square (z : Cplx F) {t : F} (tt : t*t = Cplx.norm z) :
    let u := Cplx.plus z (Cplx.ofReal t)
    Cplx.times u u = Cplx.times (Cplx.ofReal ((z.re+z.re)+(t+t))) z := by
  intro u
  apply Cplx.ext
  · change (z.re+t)*(z.re+t) + -((z.im+𝟘)*(z.im+𝟘)) =
      ((z.re+z.re)+(t+t))*z.re + -(𝟘*z.im)
    have eq : t*t = z.re*z.re + z.im*z.im := tt
    exact (show (z.re+t)*(z.re+t) + -((z.im+𝟘)*(z.im+𝟘)) =
      t*t + ((z.re*z.re + (t+t)*z.re) + -(z.im*z.im)) by fring).trans
      ((congrArg (fun q => q + ((z.re*z.re + (t+t)*z.re) + -(z.im*z.im))) eq).trans
        (by fring))
  change (z.re+t)*(z.im+𝟘) + (z.im+𝟘)*(z.re+t) =
    ((z.re+z.re)+(t+t))*z.im + 𝟘*z.re
  fring

theorem hs_divide_square {w c z : F} (live : w ≠ 𝟘) (eq : w*w = (c*c)*z) :
    ∃ y : F, y*y = z := by
  have nc : c ≠ 𝟘 := by
    intro blank
    cases blank
    exact ClaudeModel.mul_ne live live (eq.trans (by fring))
  refine ⟨w * Fld.inv c,?_⟩
  have idc : Fld.inv c * c = 𝟙 := (mulC _ _).trans (mulI nc)
  exact (show w*Fld.inv c * (w*Fld.inv c) = (w*w)*(Fld.inv c * Fld.inv c) by fring).trans
    ((congrArg (fun m => m*(Fld.inv c * Fld.inv c)) eq).trans
      ((show c*c*z*(Fld.inv c * Fld.inv c) =
          ((Fld.inv c*c)*(Fld.inv c*c))*z by fring).trans
        ((congrArg (fun m => m*m*z) idc).trans (by fring))))

/-- Construct roots without a pre-existing chart or return. When the
    translated point vanishes the original scalar was already real. -/
theorem hs_complex_squares (fixed : ∀ a : F, a† = a)
    (sign : ∀ a : F, (∃ r : F, r*r = a) ∨ (∃ s : F, s*s = -a)) :
    letI := Cplx.field fixed
    ∀ z : Cplx F, ∃ w : Cplx F, w*w = z := by
  letI := Cplx.field fixed
  intro z
  obtain ⟨t,tt⟩ := Cplx.norm_as_square fixed z
  rcases Fld.dec (z + Cplx.ofReal t) 𝟘 with blank|live
  · have neg : z = -Cplx.ofReal t := Fld.neg_unique ((addC _ _).trans blank)
    have real : Cplx.ofReal (-t) = -Cplx.ofReal t := Cplx.ext rfl Fld.neg_zero.symm
    obtain ⟨w,ww⟩ := (hs_real_square_iff (-t)).mpr (sign _)
    exact ⟨w,ww.trans (real.trans neg.symm)⟩
  obtain ⟨c,cc⟩ := (hs_real_square_iff ((z.re+z.re)+(t+t))).mpr (sign _)
  exact hs_divide_square (c := c) live ((hs_translate_square z tt).trans
    (congrArg (fun v => Cplx.times v z) cc.symm))

theorem hs_complex_return_iff (fixed : ∀ a : F, a† = a) :
    letI := Cplx.field fixed
    edgeReturn (ClaudeModel.Q : Pt (Cplx F) → Pt (Cplx F) → Prop) ↔
      ∀ a : F, (∃ r : F, r*r = a) ∨ (∃ s : F, s*s = -a) := by
  letI := Cplx.field fixed
  apply Iff.trans (hs_model_return_iff (Cplx F))
  exact ⟨fun roots a => (hs_real_square_iff a).mp (roots (Cplx.ofReal a)),
    hs_complex_squares fixed⟩

/-- A closed positive instance on the constructed ordered line. -/
theorem hs_constructed_closure :
    hs_axis_closure (ClaudeModel.Q : Pt FieldModel.Euclid.Complex →
      Pt FieldModel.Euclid.Complex → Prop) pe :=
  (hs_model_closure FieldModel.Euclid.Complex).mpr
    (hs_complex_squares FieldModel.Euclid.stable FieldModel.Euclid.total)

#print axioms hs_real_square_iff
#print axioms hs_translate_square
#print axioms hs_divide_square
#print axioms hs_complex_squares
#print axioms hs_complex_return_iff
#print axioms hs_constructed_closure
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
