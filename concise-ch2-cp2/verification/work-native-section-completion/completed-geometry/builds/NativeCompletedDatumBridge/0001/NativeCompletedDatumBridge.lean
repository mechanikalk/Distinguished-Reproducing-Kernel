import NativeCompletedPointGeometry
import NativeCauchyScalarField
import NativeCauchyScalarPositive
import NativeJointGenericSentence

/-! The Cauchy quotient supplies actual point anisotropy, native companion
geometry and both literal compact-dual kernel formulas. The Gaussian geometry
embeds faithfully with its kernels and companion preserved. No full complex
identification, analytic completion or primitive datum selection is claimed. -/
set_option genInjectivity false
set_option maxHeartbeats 0
namespace Concise.NativeCompletedDatumBridge
open NativeCompletedPointGeometry
open NativeCauchyScalars (embed star)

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
    rw [NativeCauchyScalars.embed_neg,NativeCauchyScalars.embed_mul,NativeCauchyScalars.embed_star]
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
  have hi (a : NativeGaussianRational.Scalar) :
      embed (NativeGaussianRational.inv a)=NativeCauchyScalarInverse.inverse (embed a) :=
    (NativeCauchyScalarInverse.inverse_embed a).symm
  cases face <;>
    simp only [NativeJointGenericSentence.kernel,NativeDatumPointGeometry.scalarOps,scalarOps,pointEmbed,
      hi,NativeCauchyScalars.embed_mul,NativeCauchyScalars.embed_add,NativeCauchyScalars.embed_neg,
      NativeCauchyScalars.embed_star] <;> rfl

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
