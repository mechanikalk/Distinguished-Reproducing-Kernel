import NativeIncidenceClaims

/-! Local rank and separation rules. The first return need only match
compact incidence. No repetition or normalization of the anchor is used. -/
set_option genInjectivity false
namespace Concise.NativeIncidenceClaims
open NativeClosureProof NativeCompletedScalarAlgebra
open NativeSelection (Vec generator overlap zeroVec smul overlap_zero overlap_smul_left
  dual_probe null_in_one null_above_two)
open NativeRelationSelection (Relation returned orthogonal decodes_orthogonal)
open NativeReturnObservations (overlap_star)

private theorem no_origin {m : Nat} (y : Vec m) : ¬orthogonal (zeroVec m) y := by
  intro h
  unfold orthogonal at h
  rw [overlap_zero] at h
  exact zero_ne_one (by grind only)

theorem rank_valid {m : Nat} (u v : Vec m) (P : Relation m) :
    Models (holds u v P) rankRules := by
  unfold rankRules
  refine step (unary ?_) <| step (binary ?_) <| step (unary ?_) <| step (unary ?_) <|
    step (binary ?_) <| step (ternary ?_) <| step (unary ?_) <| step (binary ?_) <|
    step (binary ?_) doneSteps
  all_goals dsimp only [holds,matching,movedUnit,couplingZero,balancedTrace,nonempty,
    notOne,separatesZero,trivialNull,bounded,two,returnedDecoding,lineZero,varies]
  · intro hw hm
    subst m
    exact zero_ne_one hw
  · intro hw ht hm
    subst m
    rw [null_in_one u v ht,overlap_zero] at hw
    exact zero_ne_one hw
  · intro h x hx
    obtain ⟨y,hy⟩ := dual_probe x hx
    refine ⟨smul (-1) y,(h _ _).mpr ?_,fun hp => ?_⟩
    · unfold orthogonal
      rw [← overlap_star,overlap_smul_left,← overlap_star x y,hy,star_one,star_mul,
        star_neg,star_one]
      grind only
    · exact no_origin _ ((h _ _).mp hp)
  · intro h x hx
    apply Classical.byContradiction
    intro hn
    obtain ⟨y,hy,hz⟩ := h x hn
    have h₀ : generator u v (zeroVec m)=zeroVec m := by
      funext i
      simp only [generator,overlap_zero,zeroVec]
      grind only
    unfold returned at hy hz
    rw [hx] at hy
    rw [h₀] at hz
    exact hz hy
  · intro h ht
    match m with
    | 0 | 1 | 2 => decide
    | n+3 =>
      obtain ⟨x,hx,he⟩ := null_above_two n u v ht
      exact False.elim (hx (h x he))
  · intro h₀ h₁ h₂
    omega
  · intro h g
    have he : returned u v P=orthogonal := funext fun x => funext fun y => propext (h x y)
    rw [he,decodes_orthogonal]
  · intro hw hc t
    unfold orthogonal
    rw [NativeIncidence.line_overlap,hw,hc]
    grind only
  · intro h hl
    exact ⟨fun t => (h _ _).mpr (hl t),fun hp => no_origin _ ((h _ _).mp hp)⟩

end Concise.NativeIncidenceClaims
