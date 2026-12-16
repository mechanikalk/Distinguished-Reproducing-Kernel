import PositiveAreaMoments

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
namespace Concise.FieldModel.PositiveArea
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast
open CycleForms AngularRead PhaseGrowth
variable {F : Type} [Fld F] {a b c d i t x y : F} {A : (Pt F → F) → F}

def positive_area_det (A : (Pt F → F) → F) (a b : F) :=
  positive_area_gram A a a * positive_area_gram A b b +
    -(positive_area_gram A a b * positive_area_gram A b a)

theorem positive_area_formula (pos : Design.Positive A)
    (law : Design.AverageLaw compactPoint A) (a b : F) :
    let d := a†*b + -(a*b†)
    d†= -d ∧ positive_area_det A a b= -(d*d) := by
  intro d
  constructor
  · unfold d
    fring
  unfold positive_area_det d
  rw [positive_area_pair pos law,positive_area_pair pos law,positive_area_pair pos law,
    positive_area_pair pos law]
  fring

/-- The first probe can be fixed at the mark. Positive reproduction
    itself gives another probe with nonzero Gram determinant. -/
theorem positive_area_live (pos : Design.Positive A)
    (law : Design.AverageLaw compactPoint A) :
    ∃ b, positive_area_det A 𝟙 b ≠ 𝟘 := by
  obtain ⟨b,moved⟩ := Design.moved_scalar (Design.on_projective pos) ((Design.chart_iff pos).mp law)
  have ne : b + -b† ≠ 𝟘 := fun eq => moved (neg_inj (neg_unique eq))
  refine ⟨b,?_⟩
  rw [(positive_area_formula pos law 𝟙 b).2,cj1,one_mul,one_mul]
  exact fun eq => mul_ne ne ne (neg_inj (eq.trans neg_zero.symm))

/-- One fixed signed area with nonzero square normalizes the skew
    difference of the two probes. Its opposite gives the other sign. -/
theorem positive_area_normalize (nz : c≠𝟘) (eq : c*c= -(d*d)) :
    (d*Fld.inv c)†= -(d*Fld.inv c) ∧ (d*Fld.inv c)*(d*Fld.inv c)= -𝟙 := by
  have sq : (d*Fld.inv c)*(d*Fld.inv c)= -𝟙 := by
    calc
      _ = d*d * (Fld.inv c * Fld.inv c) := by fring
      _ = -(c*c) * (Fld.inv c * Fld.inv c) := by rw [eq,neg_neg]
      _ = -((c*Fld.inv c)*(c*Fld.inv c)) := by fring
      _ = -𝟙 := by rw [mulI nz,mul1]
  exact ⟨forced_skew sq,sq⟩

theorem positive_area_orientation (pos : Design.Positive A)
    (law : Design.AverageLaw compactPoint A) (sk : i†= -i) (sq : i*i= -𝟙)
    (a b : F) :
    let c := i*(a†*b + -(a*b†))
    c†=c ∧ c*c=positive_area_det A a b := by
  intro c
  obtain ⟨sd,det⟩ := positive_area_formula pos law a b
  constructor
  · unfold c
    rw [cjM,sk,sd,neg_mul,mul_neg,neg_neg]
  calc
    _ = i*i * ((a†*b + -(a*b†))*(a†*b + -(a*b†))) := by unfold c; fring
    _ = _ := by rw [sq,neg_mul,one_mul,det]

theorem positive_area_at (pos : Design.Positive A)
    (law : Design.AverageLaw compactPoint A) (live : positive_area_det A a b ≠ 𝟘) :
    (∃ c : F, c†=c ∧ c*c=positive_area_det A a b) ↔
      ∃ i : F, i†= -i ∧ i*i= -𝟙 := by
  constructor
  · rintro ⟨c,_,eq⟩
    have nc : c≠𝟘 := fun z => live (eq.symm.trans (by rw [z,mul_zero]))
    exact ⟨_,positive_area_normalize nc (eq.trans (positive_area_formula pos law a b).2)⟩
  rintro ⟨i,sk,sq⟩
  exact ⟨_,positive_area_orientation pos law sk sq a b⟩

#print axioms positive_area_det
#print axioms positive_area_formula
#print axioms positive_area_live
#print axioms positive_area_normalize
#print axioms positive_area_orientation
#print axioms positive_area_at
end Concise.FieldModel.PositiveArea
