import PositiveAreaDet

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
namespace Concise.FieldModel.PositiveArea
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast
open CycleForms AngularRead PhaseGrowth
variable {F : Type} [Fld F] {a b c d i t x y : F} {A : (Pt F → F) → F}

/-- If a root is available at all, its fixedness is forced. -/
theorem positive_area_root_fixed (pos : Design.Positive A)
    (law : Design.AverageLaw compactPoint A) (eq : c*c=positive_area_det A a b) : c†=c := by
  rcases Fld.dec c 𝟘 with h|n
  · rw [h,cj0]
  obtain ⟨sk,sq⟩ := positive_area_normalize n (eq.trans (positive_area_formula pos law a b).2)
  obtain ⟨fixed,same⟩ := positive_area_orientation pos law sk sq a b
  rcases SixPhase.square_cases (eq.trans same.symm) with e|e
  · rw [e,fixed]
  rw [e,cjN,fixed]

/-- A single nonzero fixed area suffices. Its existence is equivalent
    to that of a unit skew scalar over the same field. -/
theorem positive_area_iff (pos : Design.Positive A)
    (law : Design.AverageLaw compactPoint A) :
    (∃ a b c : F, c≠𝟘 ∧ c†=c ∧ c*c=positive_area_det A a b) ↔
      ∃ i : F, i†= -i ∧ i*i= -𝟙 := by
  constructor
  · rintro ⟨a,b,c,n,_,eq⟩
    exact ⟨_,positive_area_normalize n (eq.trans (positive_area_formula pos law a b).2)⟩
  intro h
  obtain ⟨b,live⟩ := positive_area_live pos law
  obtain ⟨c,fixed,eq⟩ := (positive_area_at pos law live).mpr h
  exact ⟨_,_,c,fun z => live (eq.symm.trans (by rw [z,mul_zero])),fixed,eq⟩

theorem positive_area_all (pos : Design.Positive A)
    (law : Design.AverageLaw compactPoint A) :
    (∀ a b : F, ∃ c : F, c*c=positive_area_det A a b) ↔
      ∃ i : F, i†= -i ∧ i*i= -𝟙 := by
  constructor
  · intro all
    obtain ⟨b,live⟩ := positive_area_live pos law
    obtain ⟨c,eq⟩ := all 𝟙 b
    exact (positive_area_at pos law live).mp ⟨c,positive_area_root_fixed pos law eq,eq⟩
  rintro ⟨i,sk,sq⟩ a b
  exact ⟨_,(positive_area_orientation pos law sk sq a b).2⟩

/-- The two nodes can themselves be built from the orientation.
    They work for every pair, using the same readings as the average. -/
theorem positive_area_nodes (pos : Design.Positive A)
    (law : Design.AverageLaw compactPoint A) (sk : i†= -i) (sq : i*i= -𝟙) :
    let u := Fld.inv two * (𝟙+i)
    let v := Fld.inv two * (𝟙 + -i)
    ∀ a b, positive_area_gram A a b =
      positive_area_reading a u * positive_area_reading b u +
      positive_area_reading a v * positive_area_reading b v := by
  intro u v a b
  have half : two*Fld.inv (two : F)=𝟙 := mulI two_ne
  have fh := self_conj_inv (by fring [two]) half
  have uv : u†=v := by unfold u v; rw [cjM,fh,cjA,cj1,sk]
  have vu : v†=u := uv ▸ cjJ u
  have norm : two*u*v=𝟙 := by
    calc
      _ = (two*Fld.inv two)*Fld.inv two*(𝟙 + -(i*i)) := by unfold u v; fring
      _ = _ := by rw [half,sq,neg_neg,one_mul,mulC]; exact half
  have sum : u*u + v*v=𝟘 := by
    calc
      _ = Fld.inv two * Fld.inv two * two * (𝟙+i*i) := by unfold u v; fring [two]
      _ = _ := by rw [sq,addN,mul_zero]
  rw [positive_area_pair pos law]
  unfold positive_area_reading
  rw [uv,vu]
  calc
    _ = (two*u*v)*(a†*b + a*b†) + (u*u+v*v)*(a†*b† + a*b) := by
      rw [norm,sum,one_mul,zero_mul,add0]
    _ = _ := by fring [two]

/-- Even a factorization by two arbitrary scalar functions suffices.
    Their values need not be specified in advance as real or linear. -/
theorem positive_area_factor (pos : Design.Positive A)
    (law : Design.AverageLaw compactPoint A) :
    (∃ P Q : F → F, ∀ a b, positive_area_gram A a b=P a*P b + Q a*Q b) ↔
      ∃ i : F, i†= -i ∧ i*i= -𝟙 := by
  constructor
  · rintro ⟨P,Q,h⟩
    apply (positive_area_all pos law).mp
    intro a b
    refine ⟨P a*Q b + -(P b*Q a),?_⟩
    unfold positive_area_det
    rw [h,h,h,h]
    fring
  rintro ⟨i,sk,sq⟩
  exact ⟨fun a => positive_area_reading a (Fld.inv two * (𝟙+i)),
    fun a => positive_area_reading a (Fld.inv two * (𝟙 + -i)),
    positive_area_nodes pos law sk sq⟩

/-- Exact reproduction through just two evaluations of the
    original real readings characterizes the same unit. -/
theorem positive_area_reproduction (pos : Design.Positive A)
    (law : Design.AverageLaw compactPoint A) :
    (∃ u v : F, ∀ a b, positive_area_gram A a b =
      positive_area_reading a u * positive_area_reading b u +
      positive_area_reading a v * positive_area_reading b v) ↔
      ∃ i : F, i†= -i ∧ i*i= -𝟙 := by
  constructor
  · rintro ⟨u,v,h⟩
    exact (positive_area_factor pos law).mp
      ⟨fun a => positive_area_reading a u,fun a => positive_area_reading a v,h⟩
  rintro ⟨i,sk,sq⟩
  exact ⟨_,_,positive_area_nodes pos law sk sq⟩

#print axioms positive_area_root_fixed
#print axioms positive_area_iff
#print axioms positive_area_all
#print axioms positive_area_nodes
#print axioms positive_area_factor
#print axioms positive_area_reproduction
end Concise.FieldModel.PositiveArea
