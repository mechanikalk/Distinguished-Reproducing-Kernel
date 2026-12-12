import NativeCompletedPointGeometry
import NativeCauchyScalarField
import NativeCauchyScalarPositive
import NativeJointGenericSentence

/-! The Cauchy quotient supplies actual point anisotropy, native companion
geometry and both literal compact-dual kernel formulas. The Gaussian geometry
embeds faithfully with its kernels and companion preserved. No full complex
identification, analytic completion or primitive datum selection is claimed. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 0
namespace Concise.NativeCompletedDatumBridge
open NativeCompletedPointGeometry
open NativeCauchyScalars (embed star)

theorem embed_one : embed NativeGaussianRational.one=(1 : Scalar) := rfl

theorem embed_add (a b : NativeGaussianRational.Scalar) :
    embed (NativeGaussianRational.add a b)=NativeCauchyScalars.add (embed a) (embed b) :=
  NativeCauchyScalars.embed_add a b
theorem embed_mul (a b : NativeGaussianRational.Scalar) :
    embed (NativeGaussianRational.mul a b)=NativeCauchyScalars.mul (embed a) (embed b) :=
  NativeCauchyScalars.embed_mul a b
theorem embed_neg (a : NativeGaussianRational.Scalar) :
    embed (NativeGaussianRational.neg a)=NativeCauchyScalars.neg (embed a) :=
  NativeCauchyScalars.embed_neg a
theorem embed_star (a : NativeGaussianRational.Scalar) :
    embed (NativeGaussianRational.star a)=star (embed a) := NativeCauchyScalars.embed_star a
theorem embed_inv (a : NativeGaussianRational.Scalar) :
    embed (NativeGaussianRational.inv a)=NativeCauchyScalarInverse.inverse (embed a) :=
  (NativeCauchyScalarInverse.inverse_embed a).symm

def scalarOps : NativeJointTypedMeaning.ScalarOps Scalar :=
  ⟨0,1,NativeCauchyScalars.neg,NativeCauchyScalars.add,NativeCauchyScalars.mul,
    NativeCauchyScalarInverse.inverse,star⟩

theorem point_anisotropy (x : Point) (h : pointNorm x=0) : x=origin := by
  have hz := NativeCauchyScalarPositive.anisotropy x.1 x.2 h
  exact Prod.ext hz.1 hz.2

theorem phaseCompanion_fixed_point_free (delta : Scalar) (x : Point)
    (h : phaseCompanion delta x=x) : x=origin := by
  apply point_anisotropy x
  have ho := phaseCompanion_orthogonal delta x
  rw [h] at ho
  exact ho

theorem quarterTurn_fixed_point_free (x : Point) (h : quarterTurn.act x=x) : x=origin :=
  phaseCompanion_fixed_point_free 1 x h

def pointEmbed (x : NativeDatumPointGeometry.Point) : Point := (embed x.1,embed x.2)

theorem pointEmbed_injective (x y : NativeDatumPointGeometry.Point) (h : pointEmbed x=pointEmbed y) : x=y :=
  Prod.ext (NativeCauchyScalars.embed_injective (congrArg Prod.fst h))
    (NativeCauchyScalars.embed_injective (congrArg Prod.snd h))

theorem embed_phaseCompanion (delta : NativeGaussianRational.Scalar) (x : NativeDatumPointGeometry.Point) :
    pointEmbed (NativeDatumPointGeometry.phaseCompanion delta x)=phaseCompanion (embed delta) (pointEmbed x) := by
  apply Prod.ext
  · change embed (NativeGaussianRational.neg (NativeGaussianRational.mul delta (NativeGaussianRational.star x.2))) = -embed delta*star (embed x.2)
    rw [embed_neg,embed_mul,embed_star]
    change -(embed delta*star (embed x.2)) = -embed delta*star (embed x.2)
    grind
  · exact NativeCauchyScalars.embed_mul delta (NativeGaussianRational.star x.1)

theorem embed_pointReflect (x : NativeDatumPointGeometry.Point) :
    pointEmbed (NativeDatumPointGeometry.pointReflect x)=pointReflect (pointEmbed x) :=
  Prod.ext rfl (NativeCauchyScalars.embed_neg x.2)

/-- Both exact native kernels are preserved by the constructed scalar embedding. -/
theorem embed_kernel (face : Bool) (x y : NativeDatumPointGeometry.Point) :
    embed (NativeJointGenericSentence.kernel (Index := Unit) NativeDatumPointGeometry.scalarOps face x y) =
      NativeJointGenericSentence.kernel (Index := Unit) scalarOps face (pointEmbed x) (pointEmbed y) := by
  cases face with
  | false =>
    change embed (NativeGaussianRational.inv _) = NativeCauchyScalarInverse.inverse _
    rw [embed_inv]
    congr 1
    simp only [embed_mul,embed_add,embed_neg,embed_star,embed_one]
  | true =>
    change embed (NativeGaussianRational.mul _ _) = NativeCauchyScalars.mul _ _
    simp only [embed_mul,embed_add,embed_star,embed_one]

/-- The exact existing native companion predicate, with its actual unit-direction domain. -/
theorem native_companion (Index : Type)
    (s : NativeJointGenericSentence.State (Scalar := Scalar) (Index := Index))
    (hu : pointNorm s.2.2.1=1) :
    NativeJointGenericSentence.Companion scalarOps s (phaseCompanion s.2.1 s.2.2.1) := by
  refine ⟨phaseCompanion_orthogonal _ _,?_⟩
  change determinant s.2.2.1 (phaseCompanion s.2.1 s.2.2.1)=s.2.1
  rw [phaseCompanion_determinant,hu]
  grind

end Concise.NativeCompletedDatumBridge
