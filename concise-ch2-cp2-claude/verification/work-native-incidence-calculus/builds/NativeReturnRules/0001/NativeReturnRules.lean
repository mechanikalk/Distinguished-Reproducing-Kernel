import NativeIncidenceClaims

/-! Validation of the ten return steps, each from its listed premises.
Skewness and isometry force the square on every coordinate. The inverse
then lets repetition identify the entering relation at arbitrary points. -/
set_option genInjectivity false
set_option maxHeartbeats 1800000
namespace Concise.NativeIncidenceClaims
open NativeClosureProof NativeCompletedScalarAlgebra
open NativeSelection (Vec generator overlap smul axis overlap_axis generator_smul admits_of_isometry)
open NativeRelationSelection (Relation returned orthogonal isometry_of_zeros decodes_orthogonal)
open NativeReturnObservations (generator_skew)

theorem return_valid {m : Nat} (u v : Vec m) (P : Relation m) :
    Models (holds u v P) returnRules := by
  unfold returnRules
  refine step (binary ?_) ?_
  · intro hm hr x y
    exact ((hm (generator u v x) (generator u v y)).symm.trans (hr x y)).trans (hm x y)
  refine step (unary ?_) ?_
  · intro h
    exact isometry_of_zeros u v h
  refine step (binary ?_) ?_
  · intro hi hw
    exact (hi u u).symm.trans hw
  refine step (unary ?_) ?_
  · intro hi
    exact admits_of_isometry u v hi
  refine step (unary ?_) ?_
  · intro hi x
    funext i
    have hz := generator_skew u v (generator u v x) (axis i 1)
    rw [hi,overlap_axis,overlap_axis,star_one] at hz
    unfold smul
    grind only
  refine step (ternary ?_) ?_
  · intro hu ht ha sign
    exact ⟨hu,ht,ha sign⟩
  refine step (unary ?_) ?_
  · intro hs x
    have he : smul (-1) (generator u v (generator u v x))=x := by
      rw [hs]
      funext i
      unfold smul
      grind only
    exact ⟨(generator_smul _ _ _ _).trans he,he⟩
  refine step (ternary ?_) ?_
  · intro hm hr hi
    funext x y
    have he := hr (smul (-1) (generator u v x)) (smul (-1) (generator u v y))
    change returned u v P (generator u v _) (generator u v _) ↔
      P (generator u v _) (generator u v _) at he
    rw [(hi x).1,(hi y).1] at he
    exact propext (he.symm.trans (hm x y))
  refine step (unary ?_) ?_
  · intro hc g
    change P=orthogonal at hc
    subst P
    exact decodes_orthogonal g
  refine step (unary ?_) doneSteps
  · intro hd k
    constructor
    · rintro ⟨g,hg,hk⟩
      rw [(hd g).mp hg] at hk
      exact funext fun sign => funext fun x => funext fun y => hk sign x y
    · rintro rfl
      exact ⟨overlap,(hd _).mpr rfl,fun _ _ _ => rfl⟩

end Concise.NativeIncidenceClaims
