import NativeObservableScalars
import NativeJointSignedFamily

/-! Orthogonality, lines, and projected feet can be read from equality of
kernel values. The orthogonality test uses both signed formulas. The line
comparison needs only compact probes, including the anchor and its half. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 2000000
namespace Concise.NativeKernelProjection
open NativeSelection
open NativeCompletedScalarAlgebra
open NativeCompletedPointGeometry (Point pairing determinant origin phaseCompanion pointNorm)
open NativeCompletedCompanionScalars (scalarAction)
open NativeJointSigned (NKernel kernel_eq kernel_origin selected_specified specified_eq_selected)

abbrev Kernels := Bool → NKernel
abbrev K : Kernels := NativeJointSigned.canonical

def Orth (k : Kernels) (x y : Point) : Prop := ∀ face, k face x y=k face origin origin
def Line (k : Kernels) (a y : Point) : Prop := ∀ t, Orth k a t → Orth k y t
def KernelFoot (k : Kernels) (a x y : Point) : Prop :=
  Line k a y ∧ ∀ t, Line k a t → k true y t=k true x t

theorem orth_iff (x y : Point) : Orth K x y ↔ pairing y x=0 := by
  constructor
  · intro h
    have h₁ := h true
    have h₂ := h false
    unfold K at h₁ h₂
    rw [kernel_eq,kernel_origin] at h₁ h₂
    change (1+pairing y x)^3=1 at h₁
    have hi := congrArg NativeCauchyScalarInverse.inverse h₂
    change NativeCauchyScalarInverse.inverse (NativeCauchyScalarInverse.inverse
      ((1-pairing y x)^3))=NativeCauchyScalarInverse.inverse 1 at hi
    rw [NativeCauchyScalarInverse.inverse_inverse,show NativeCauchyScalarInverse.inverse 1=1
      from NativeCauchyScalarInverse.inverse_one] at hi
    grind only
  · intro h face
    unfold K
    rw [kernel_eq,h,kernel_eq]
    have hz : pairing origin origin=0 := by unfold pairing origin; grind
    rw [hz]

theorem line_scale (a : Point) (b : Scalar) : Line K a (scalarAction b a) := by
  intro t ht
  rw [orth_iff] at ht ⊢
  unfold pairing scalarAction at *
  grind only

theorem line_determinant {a y : Point} (hy : Line K a y) : determinant a y=0 := by
  have h := (orth_iff _ _).mp (hy (phaseCompanion 1 a)
    ((orth_iff _ _).mpr (NativeJointSigned.reverse_orthogonal _ _
      (NativeCompletedPointGeometry.phaseCompanion_orthogonal _ _))))
  simp only [phaseCompanion,pairing,star_mul,star_neg,star_one,star_involutive] at h
  unfold determinant
  grind only

theorem on_line {a y : Point} (ha : pointNorm a=1) (hy : Line K a y) :
    y=scalarAction (pairing a y) a :=
  (foot_iff a y y ha).mp ⟨line_determinant hy,rfl⟩

theorem pairing_scale (r : Scalar) (t x : Point) :
    pairing (scalarAction r t) x=star r*pairing t x := by
  simp only [pairing,scalarAction,star_mul]
  grind

theorem odd_on_line {a x y : Point}
    (h : ∀ t, Line K a t → K true y t=K true x t)
    (r : Scalar) (hr : star r=r) :
    6*(r*pairing a y)+2*(r*pairing a y)^3=6*(r*pairing a x)+2*(r*pairing a x)^3 := by
  have hp := h _ (line_scale a r)
  have hn := h _ (line_scale a (-r))
  unfold K at hp hn
  rw [kernel_eq,kernel_eq,pairing_scale,pairing_scale,hr] at hp
  rw [kernel_eq,kernel_eq,pairing_scale,pairing_scale,star_neg,hr,
    show -r*pairing a y= -(r*pairing a y) by grind,
    show -r*pairing a x= -(r*pairing a x) by grind] at hn
  exact profile_cubic _ _ hp hn

theorem kernelFoot_iff {a : Point} (ha : pointNorm a=1) (x y : Point) :
    KernelFoot K a x y ↔ Foot a x y := by
  constructor
  · rintro ⟨hy,h⟩
    refine ⟨line_determinant hy,?_⟩
    have hp := odd_on_line h 1 star_one
    have hh := odd_on_line h (rat (1/2)) (rat_star _)
    have ht : rat (1/2)+rat (1/2)=1 := by
      rw [← rat_add,show (1/2+1/2 : Rat)=1 by grind,rat_one]
    grind only
  · intro h
    constructor
    · rw [(foot_iff _ _ _ ha).mp h]
      exact line_scale _ _
    · intro t ht
      rw [on_line ha ht]
      unfold K
      rw [kernel_eq,kernel_eq,pairing_scale,pairing_scale,h.2]

theorem unique_projection {a : Point} (ha : pointNorm a=1) (x : Point) :
    ∃ y, KernelFoot K a x y ∧ ∀ z, KernelFoot K a x z → z=y := by
  refine ⟨project a x,?_,fun z hz => (foot_iff _ _ _ ha).mp ((kernelFoot_iff ha x z).mp hz)⟩
  exact (kernelFoot_iff ha _ _).mpr ((foot_iff _ _ _ ha).mpr rfl)

/-- The resulting test uses only the selected actions, anchors, and equality
of signed kernel samples. It makes no reference to scalar coordinate maps. -/
def Compatible (k : Kernels) (F : Point → Point) : Prop :=
  ∀ u v : Vec 2, Joint u v → (∀ x, F (action u v x)=action u v (F x)) ∧
    ∀ x y, KernelFoot k (point u) x y → KernelFoot k (point u) (F x) (F y)

theorem compatible_iff (F : Point → Point) : Compatible K F ↔ Observable F := by
  constructor
  · intro h
    refine ⟨fun u v hJ => (h u v hJ).1,?_⟩
    intro u v hJ x y hxy
    have hu : pointNorm (point u)=1 := (overlap_pairing u u).symm.trans (hJ true).1
    exact (kernelFoot_iff hu _ _).mp ((h u v hJ).2 x y ((kernelFoot_iff hu _ _).mpr hxy))
  · intro h u v hJ
    have hu : pointNorm (point u)=1 := (overlap_pairing u u).symm.trans (hJ true).1
    exact ⟨h.1 u v hJ,fun x y hxy => (kernelFoot_iff hu _ _).mpr
      (h.2 u v hJ x y ((kernelFoot_iff hu _ _).mp hxy))⟩

theorem solution_scalar_iff {I : Type} (f : NativeJointSigned.Family I)
    (hf : NativeJointSigned.Specified I f) (F : Point → Point) :
    Compatible f.1 F ↔ ∃ a, F=scalarAction a ∧ ∀ b, F=scalarAction b → b=a := by
  rw [specified_eq_selected f hf]
  exact (compatible_iff F).trans (observable_iff F)

end Concise.NativeKernelProjection
