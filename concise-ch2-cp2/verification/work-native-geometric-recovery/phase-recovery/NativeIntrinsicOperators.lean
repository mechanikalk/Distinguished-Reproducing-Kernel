import NativeIntrinsicSum
import NativeCompletedQuadranceAffine

/-! Arithmetic of endomorphisms. Only the specified family enters the
tests. The unit is the identity map. The adjoint and the reciprocal
are determined among unrestricted point maps. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 1800000
namespace Concise.NativeIntrinsicOperators
open NativeCompletedPointGeometry (Point origin pointAdd pointNeg pairing pairing_hermitian)
open NativeCompletedScalarAlgebra
open NativeJointSigned (Input Family Specified selected specified_eq_selected selected_specified
  seed action action_square kernel_eq)
open NativeCompletedCompanionScalars
open NativeKernelProjection (K Kernels)
open NativeSelectedEvents (Visible visible_scalar visible_iff)
open NativeAxisConstruction (ConstantRow zero_iff)
open NativeIntrinsicSum (Neutral Projects)
abbrev Map := Point → Point
variable {I : Type} {f : Family I}

def ScalarMap (I : Type) (k : Kernels) (F : Map) : Prop :=
  ∀ sign, Visible I sign k F

def Vanishes (k : Kernels) (F : Map) : Prop := ∀ x, ConstantRow k (F x)
def Adjoint (k : Kernels) (F G : Map) : Prop := ∀ sign x y, k sign (F x) y=k sign x (G y)

def Reciprocal (k : Kernels) (F G : Map) : Prop :=
  (Vanishes k F ∧ Vanishes k G) ∨ (∀ x, F (G x)=x)

def Opposite (I : Type) (F H : Map) : Prop :=
  ∀ sign (s : Input sign I) x, H x=action s (action s (F x))

theorem map_iff (hf : Specified I f) (F : Map) :
    ScalarMap I f.1 F ↔ ∃ a, F=scalarAction a ∧ ∀ b, F=scalarAction b → b=a :=
  ⟨fun h => (visible_scalar f hf true F).mp (h true),
    fun h sign => (visible_scalar f hf sign F).mpr h⟩

theorem scalar_map (hf : Specified I f) (a : Scalar) : ScalarMap I f.1 (scalarAction a) :=
  (map_iff hf _).mpr ⟨a,rfl,fun b h => scalarAction_faithful b a (fun x => congrFun h.symm x)⟩

theorem vanishes_iff (hf : Specified I f) (F : Map) : Vanishes f.1 F ↔ F=scalarAction 0 := by
  rw [specified_eq_selected _ hf]
  constructor
  · intro h
    funext x
    exact ((zero_iff _).mp (h x)).trans (scalarAction_zero x).symm
  · rintro rfl x
    exact (zero_iff _).mpr (scalarAction_zero x)

theorem separates (hf : Specified I f) (y z : Point)
    (h : ∀ sign x, f.1 sign x y=f.1 sign x z) : y=z := by
  have hp (x : Point) : pairing y x=pairing z x := by
    rw [← NativeCompletedQuadrance.readOverlap_eq _ hf,← NativeCompletedQuadrance.readOverlap_eq _ hf]
    simp only [NativeCompletedQuadrance.readOverlap,NativeCompletedQuadrance.oddPart,h]
  have hr (x : Point) : pairing x y=pairing x z := by
    rw [← pairing_hermitian,hp,pairing_hermitian]
  exact NativeJointSigned.equal_of_frame (seed true I) _ _ (hr _) (hr _)

theorem adjoint_iff (hf : Specified I f) (a : Scalar) (G : Map) :
    Adjoint f.1 (scalarAction a) G ↔ G=scalarAction (star a) := by
  have hs : Adjoint f.1 (scalarAction a) (scalarAction (star a)) := by
    rw [specified_eq_selected _ hf]
    intro sign x y
    change K sign _ _=K sign _ _
    unfold K
    rw [kernel_eq,kernel_eq]
    congr 1
    simp only [pairing,scalarAction,star_mul,star_involutive]
    grind only
  constructor
  · intro h
    funext y
    exact separates hf _ _ fun s x => (h s x y).symm.trans (hs s x y)
  · rintro rfl
    exact hs

theorem reciprocal_iff (hf : Specified I f) (a : Scalar) (G : Map) :
    Reciprocal f.1 (scalarAction a) G ↔ G=scalarAction a⁻¹ := by
  unfold Reciprocal
  rw [vanishes_iff hf,vanishes_iff hf]
  by_cases ha : a=0
  · subst a
    rw [show (0 : Scalar)⁻¹=0 from NativeCauchyScalarInverse.inverse_zero]
    constructor
    · rintro (h|h)
      · exact h.2
      · have h0 : origin=NativeCompletedPointGeometry.firstAxis :=
          (scalarAction_zero _).symm.trans (h _)
        exact False.elim (NativeCauchyScalars.zero_ne_one (congrArg Prod.fst h0))
    · exact fun h => Or.inl ⟨rfl,h⟩
  · constructor
    · rintro (h|h)
      · exact False.elim (ha (scalarAction_faithful _ _ (fun x => congrFun h.1 x)))
      · exact inverse_unique _ ha _ h
    · rintro rfl
      exact Or.inr (inverse_right _ ha)

theorem opposite_iff (I : Type) (a : Scalar) (H : Map) :
    Opposite I (scalarAction a) H ↔ H=scalarAction (-a) := by
  constructor
  · intro h
    funext x
    rw [h true (seed true I),action_square,scalarAction_neg]
  · rintro rfl sign s x
    rw [action_square,scalarAction_neg]

/-- This conclusion includes the left inverse even though the nonzero
branch of the diagram only asks for a right preimage. -/
theorem two_sided (hf : Specified I f) (F : Map) (h : ScalarMap I f.1 F)
    (hn : ¬ Vanishes f.1 F) :
    ∃ G, ScalarMap I f.1 G ∧ (∀ x, G (F x)=x) ∧ (∀ x, F (G x)=x) ∧
      ∀ H, (∀ x, F (H x)=x) → H=G := by
  obtain ⟨a,rfl,_⟩ := (map_iff hf F).mp h
  have ha : a≠0 := fun he => hn ((vanishes_iff hf _).mpr (congrArg scalarAction he))
  exact ⟨_,scalar_map hf _,inverse_left _ ha,inverse_right _ ha,inverse_unique _ ha⟩

/-- The star used in anisotropy can be characterized solely by equal
kernel values. The zero operator is detected by its constant rows. -/
theorem anisotropy (hf : Specified I f) (B : Point → Point → Point)
    (hn : Neutral f.1 B) (hp : Projects I f.1 B) (F G U V : Map)
    (hF : ScalarMap I f.1 F) (hG : ScalarMap I f.1 G)
    (hu : Adjoint f.1 F U) (hv : Adjoint f.1 G V) :
    Vanishes f.1 (fun x => B (U (F x)) (V (G x))) ↔ Vanishes f.1 F ∧ Vanishes f.1 G := by
  obtain ⟨a,rfl,_⟩ := (map_iff hf F).mp hF
  obtain ⟨b,rfl,_⟩ := (map_iff hf G).mp hG
  rw [(adjoint_iff hf _ _).mp hu,(adjoint_iff hf _ _).mp hv,
    (NativeIntrinsicSum.sum_iff f hf B).mp ⟨hn,hp⟩,vanishes_iff hf,vanishes_iff hf,vanishes_iff hf]
  simp only [NativeAxisConstruction.pointSum_eq,← scalarAction_mul,← scalarAction_add]
  have hz (c : Scalar) : scalarAction c=scalarAction 0 ↔ c=0 :=
    ⟨fun h => scalarAction_faithful _ _ (fun x => congrFun h x),congrArg scalarAction⟩
  rw [hz,hz,hz]
  exact ⟨NativeCauchyScalarPositive.anisotropy _ _,by rintro ⟨rfl,rfl⟩; grind⟩

end Concise.NativeIntrinsicOperators
