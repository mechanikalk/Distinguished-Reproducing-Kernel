import NativeIncidenceClaims

/-! Validate each local inference, including the conjugate equation,
separately from running the proof search. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 2200000
namespace Concise.NativeIncidenceClaims
open NativeClosureProof NativeCompletedScalarAlgebra NativeSelection
open NativeRelationSelection (Relation returned orthogonal)
open NativeReturnObservations (generator_skew overlap_star anchor_response)
variable {m : Nat}

theorem mark_valid (u v : Vec m) (P : Relation m) : Models (holds u v P) markRules := by
  refine step (binary ?_) (step (unary ?_) (step (unary ?_) (step (binary ?_)
    (step (binary ?_) (step (unary ?_) (step (binary ?_) (step (unary ?_) doneSteps)))))))
  · exact fun ha hb => (ha _ _).mp hb
  · change orthogonal _ _ → 1+(-overlap (generator u v u) (generator u v u)+
      overlap (generator u v u) u)=0
    unfold orthogonal
    rw [NativeIncidence.line_overlap]
    grind only
  · let w := generator u v u
    change 1+(-overlap w w+overlap w u)=0 → 1+(-overlap w w+ -overlap w u)=0
    intro h
    have hs : star (overlap w u)= -overlap w u := by
      rw [overlap_star]
      exact (show overlap u w= -overlap w u by
        have he : overlap w u= -overlap u w := generator_skew u v u u
        grind only)
    have he := congrArg star h
    rw [star_add,star_one,star_add,star_neg,overlap_star w w,hs,star_zero] at he
    exact he
  · let w := generator u v u
    change 1+(-overlap w w+overlap w u)=0 → 1+(-overlap w w+ -overlap w u)=0 → overlap w w=1
    intro h g
    have hn : (2 : Scalar)≠0 := NativeCauchyScalars.two_ne_zero
    have hh := ((mul_eq_zero_iff 2 (overlap w w-1)).mp (by grind only)).resolve_left hn
    grind only
  · let w := generator u v u
    change 1+(-overlap w w+overlap w u)=0 → 1+(-overlap w w+ -overlap w u)=0 → overlap w u=0
    intro h g
    exact ((mul_eq_zero_iff 2 (overlap w u)).mp (by grind only)).resolve_left
      NativeCauchyScalars.two_ne_zero
  · change overlap (generator u v u) (generator u v u)=1 → overlap u u≠0
    intro hn hz
    have ha : generator u v u=smul (overlap u v+pairTrace u v) u := by
      funext i
      unfold generator smul
      rw [hz]
      grind only
    rw [ha,overlap_scale,hz] at hn
    exact zero_ne_one (by grind only)
  · change overlap (generator u v u) u=0 → overlap u u≠0 → pairTrace u v=0
    rw [anchor_response]
    intro h hn
    have hh := ((mul_eq_zero_iff _ _).mp h).resolve_right hn
    exact ((mul_eq_zero_iff _ _).mp hh).resolve_left NativeCauchyScalars.two_ne_zero
  · change pairTrace u v=0 → generatorTrace u v=0
    intro h
    rw [trace_formula,h]
    grind only

theorem converse_valid (u v : Vec m) (P : Relation m) : Models (holds u v P) converseRules := by
  refine step (unary ?_) (step (unary ?_) (step (unary ?_) (step (binary ?_)
    (step (unary ?_) (step (unary ?_) (step (binary ?_) (step (binary ?_)
    (step (binary ?_) (step (binary ?_) (step (unary ?_) (step (ternary ?_)
    (step (unary ?_) doneSteps))))))))))))
  · exact fun h => (h true).1
  · exact fun h => (h true).2.1
  · exact fun h sign => (h sign).2.2
  · change (∀ sign, Admits sign u v) → m=2 → _
    intro ha he
    subst m
    exact global_isometry ((admits_iff _ _ _).mp (ha true)).2
  · exact balanced u v
  · change pairTrace u v=0 → overlap (generator u v u) u=0
    intro h
    rw [anchor_response,h]
    grind only
  · exact fun hu hi => (hi u u).trans hu
  · change (∀ x y, overlap (generator u v x) (generator u v y)=overlap x y) →
      P=orthogonal → ∀ x y, returned u v P x y ↔ orthogonal x y
    rintro hi rfl x y
    unfold returned orthogonal
    rw [hi]
  · change (∀ x y, returned u v P x y ↔ orthogonal x y) →
      (∀ x y, overlap (generator u v x) (generator u v y)=overlap x y) →
      ∀ x y, returned u v (returned u v P) x y ↔ returned u v P x y
    intro hm hi x y
    have hh := hm (generator u v x) (generator u v y)
    unfold orthogonal at hh
    rw [hi] at hh
    exact hh.trans (hm x y).symm
  · exact fun hl hm => (hm _ _).mpr (hl 1)
  · change overlap u u=1 → m≠0
    rintro h rfl
    exact zero_ne_one h
  · change overlap u u=1 → generatorTrace u v=0 →
      (∀ x, generator u v x=zeroVec m → x=zeroVec m) → m≠1
    rintro hu ht hn rfl
    rw [hn u (null_in_one _ _ ht),overlap_zero] at hu
    exact zero_ne_one hu
  · exact fun ha => no_null_vector true u v ((admits_iff _ _ _).mp (ha true)).2

end Concise.NativeIncidenceClaims
