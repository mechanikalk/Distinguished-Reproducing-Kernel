import NativeReplayOutputAxis
import NativeReplayOutputSlides

/-! The finite triangle test on one radial, together with moves along
equal incidence tests, determines both signed readouts on the entire
affine plane. No sign-specific exception at a pole is an input. -/
set_option genInjectivity false
set_option maxHeartbeats 2500000
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (ChartMap Origin)
open NativeCompletedScalarAlgebra
open NativeRelationSelection (orthogonal)
open NativeSelection (profile)
variable {X : Type} {Q : X → X → Prop} {e f : X}

theorem secant_triangle_domain (C : ChartMap Q) (sign : Bool) (t : Scalar) :
    (∃ p z, PolarChord Q C.E C.F (C.axisPoint t) p ∧
      SecantTriangle Q C.E C.F sign (C.axisPoint t) p z) ↔ ¬ Q (C.axisPoint t) C.E := by
  constructor
  · rintro ⟨_,_,_,u,h,_,_,_,_,_,hu,_⟩
    exact (project_edge_domain C (C.on_axis _)).mp ⟨u,h,hu⟩
  · intro hn
    obtain ⟨_,_,hp⟩ := (project_edge_domain C (C.on_axis _)).mpr hn
    have ht := ((project_edge_iff C _ _ _).mp hp).1
    exact ⟨_,_,(polar_chord_iff C _ _).mpr rfl,(secant_triangle_iff C sign t ht _).mpr rfl⟩

private theorem reorient (sign : Bool) (t : Scalar) :
    secantValue sign t=profile sign 3 (oriented sign t) := by
  cases sign with
  | true => rfl
  | false =>
    change ((1+t)^3 : Scalar)⁻¹=((1- -t)^3 : Scalar)⁻¹
    rw [show 1- -t=1+t by grind only]

theorem secant_coordinates (C : ChartMap Q) (sign : Bool) (k : X → X → X) :
    SecantReadout Q C.E C.F sign k ↔
    ∀ a b c d, k (C.xy a b) (C.xy c d)=C.axisPoint (profile sign 3 (a*star c+b*star d)) := by
  constructor
  · rintro ⟨hs,ht⟩ a b c d
    rw [hs.reduce C]
    let t := a*star c+b*star d
    have ha := (axis_secants_iff C sign k).mp ht (oriented sign t)
    have hi : oriented sign (oriented sign t)=t := by
      cases sign
      · change - -t=t
        grind only
      · rfl
    rw [reorient,hi] at ha
    exact ha
  · intro hg
    refine ⟨slides_of_pairing C (fun t => C.axisPoint (profile sign 3 t)) hg,?_⟩
    apply (axis_secants_iff C sign k).mpr
    intro t
    have hp := hg (oriented sign t) 0 1 0
    rw [star_one,star_zero,show oriented sign t*1+0*0=oriented sign t by grind only,
      ← reorient] at hp
    exact hp

theorem secant_readout_iff (l : Relabel (@orthogonal 2) Q) (h : Frame Q e f)
    (sign : Bool) (k : X → X → X) :
    SecantReadout Q e f sign k ↔ ∀ x y, SignedVolume Q e f sign x y (k x y) := by
  obtain ⟨C,rfl,rfl⟩ := chart_of_frame l h
  rw [secant_coordinates C]
  constructor
  · intro g x y
    obtain ⟨a,b,rfl⟩ := C.exists_xy x
    obtain ⟨c,d,rfl⟩ := C.exists_xy y
    exact (signed_iff C _ _ _ _ _ _).mpr (g a b c d)
  · exact fun g a b c d => (signed_iff C sign a b c d _).mp (g _ _)

theorem secant_pole_iff (C : ChartMap Q) {sign : Bool} {k : X → X → X}
    (h : SecantReadout Q C.E C.F sign k) (a b c d : Scalar) :
    Origin Q (k (C.xy a b) (C.xy c d)) ↔ Q (C.xy (oriented sign a) (oriented sign b)) (C.xy c d) := by
  have hz (t : Scalar) : t^3=0 ↔ t=0 := by
    rw [show t^3=t*t*t by grind only,mul_eq_zero_iff,mul_eq_zero_iff]
    exact ⟨fun h => h.elim (fun ht => ht.elim id id) id,fun ht => .inr ht⟩
  have hi (t : Scalar) : t⁻¹=0 ↔ t=0 := by
    constructor
    · exact fun he => Classical.byContradiction (fun ht =>
        NativeCauchyScalarInverse.inverse_nonzero _ ht he)
    · rintro rfl
      exact NativeCauchyScalarInverse.inverse_zero
  rw [(secant_coordinates C _ _).mp h,C.origin,C.axis_eq,C.incident]
  cases sign with
  | true => exact hz _
  | false =>
    change ((1-(a*star c+b*star d))^3 : Scalar)⁻¹=0 ↔ 1+(-a*star c+ -b*star d)=0
    rw [hi,hz]
    constructor <;> intro he <;> grind only

#print axioms secant_triangle_domain
#print axioms secant_coordinates
#print axioms secant_readout_iff
#print axioms secant_pole_iff
end Concise.NativeIncidenceDiagram
