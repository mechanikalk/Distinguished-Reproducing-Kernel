import NativeSelectedFrame
import NativeCompletedJointMeaning

/-! The joint relation forces the returned kernel and renewed admission.
The argument uses the derived companion and its two-coordinate pairing.
No kernel invariance, unitarity or return identity is assumed. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 2000000
namespace Concise.NativeJointSigned
open NativeCompletedPointGeometry
open NativeCauchyScalars (star)
open NativeSelection (act act_formula companion_by_frame)
open NativeCompletedDatumBridge (scalarOps)

abbrev NState (I : Type) := NativeJointGenericSentence.State (Scalar := Scalar) (Index := I)
abbrev NOutput (I : Type) := NativeJointGenericSentence.Output (Scalar := Scalar) (Index := I)
abbrev NKernel := Point → Point → Scalar

def canonical (face : Bool) : NKernel :=
  NativeJointGenericSentence.kernel (Index := Unit) scalarOps face

theorem companion_eq {I : Type} (s : NState I) (v : Point) (hu : pointNorm s.2.2.1=1)
    (hv : NativeJointGenericSentence.Companion scalarOps s v) :
    v=phaseCompanion s.2.1 s.2.2.1 := by
  have hd : determinant s.2.2.1 v=s.2.1 := hv.2
  rw [← hd]
  exact companion_by_frame _ _ hu hv.1

theorem reverse_orthogonal (u v : Point) (ho : pairing u v=0) : pairing v u=0 := by
  rw [← pairing_hermitian,ho,star_zero]

theorem action_components (u v x : Point) (hu : pairing u u=1)
    (hv : pairing v v=1) (ho : pairing u v=0) :
    pairing u (act u v x)=pairing v x ∧ pairing v (act u v x)= -pairing u x := by
  have ho' := reverse_orthogonal u v ho
  rw [act_formula,ho,ho']
  simp only [pairing] at *
  constructor <;> grind only

theorem resolve_pairing (u : Point) (d : Scalar) (hu : pointNorm u=1) (hd : PhaseUnit d)
    (x y : Point) :
    pairing x y = star (pairing u x)*pairing u y +
      star (pairing (phaseCompanion d u) x)*pairing (phaseCompanion d u) y := by
  simp only [pointNorm,pairing,PhaseUnit,phaseCompanion,star_add,star_mul,
    star_neg,star_involutive] at *
  grind only

theorem action_preserves_pairing (u : Point) (d : Scalar) (hu : pointNorm u=1)
    (hd : PhaseUnit d) (x y : Point) :
    pairing (act u (phaseCompanion d u) x) (act u (phaseCompanion d u) y) = pairing x y := by
  have hc (z : Point) := action_components u (phaseCompanion d u) z hu
    ((phaseCompanion_norm d hd u).trans hu) (phaseCompanion_orthogonal d u)
  rw [resolve_pairing u d hu hd, (hc x).1,(hc y).1,(hc x).2,(hc y).2,star_neg,
    resolve_pairing u d hu hd x y]
  grind only

theorem kernel_eq (face : Bool) (x y : Point) :
    canonical face x y = NativeSelection.profile face 3 (pairing y x) := by
  have h := (NativeSelection.point_kernel face (NativeSelection.vector x) (NativeSelection.vector y)).symm
  rw [NativeSelection.point_vector,NativeSelection.point_vector] at h
  change canonical face x y = _ at h
  exact h.trans (congrArg (NativeSelection.profile face 3)
    (NativeSelection.overlap_pairing (NativeSelection.vector x) (NativeSelection.vector y)))

theorem return_kernel (face : Bool) (u : Point) (d : Scalar) (hu : pointNorm u=1)
    (hd : PhaseUnit d) (x y : Point) :
    canonical face (act u (phaseCompanion d u) x) (act u (phaseCompanion d u) y) =
      canonical face x y := by
  rw [kernel_eq,kernel_eq,action_preserves_pairing u d hu hd]

theorem exact_return {I : Type} {face : Bool} {s : NState I} {y : NOutput I}
    (h : NativeJointGenericSentence.Relation scalarOps face s y) :
    y.1=canonical face ∧ NativeJointGenericSentence.Admitted scalarOps face y.2 := by
  obtain ⟨_,⟨hk,hd,hu⟩,v,hv,hret,hfirst,hphase,hdir,_⟩ := h
  have he := companion_eq s v hu hv
  subst v
  have hK : y.1=canonical face := by
    rw [hret,hk]
    exact funext (fun x => funext (return_kernel face s.2.2.1 s.2.1 hu hd x))
  refine ⟨hK,hfirst.trans hK,?_,?_⟩
  · rw [hphase]; exact hd
  · rw [hdir]
    exact (action_preserves_pairing s.2.2.1 s.2.1 hu hd s.2.2.1 s.2.2.1).trans hu

end Concise.NativeJointSigned
