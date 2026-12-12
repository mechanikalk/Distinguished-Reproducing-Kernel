import NativeIncidenceSupport

/-! Self-implications leave all models and least consequences unchanged.
The requirement of an explicit producer for each truth is sensitive to
these extra rules, even in concrete geometric interpretations. -/
set_option genInjectivity false
set_option maxHeartbeats 1800000
namespace Concise.NativeIncidenceClaims
open NativeClosureProof
open NativeSelection (Vec zeroVec)
open NativeRelationSelection (Relation orthogonal)
open NativeCompletedScalarAlgebra (Scalar zero_ne_one)

def selfRules : Table := (List.range 30).map (fun i => ([i],i))
def enlarged : Table := theory ++ selfRules

theorem enlarged_models (V : Interpretation) : Models V enlarged ↔ Models V theory := by
  constructor
  · exact fun h r hr => h r (List.mem_append.mpr (.inl hr))
  · intro h
    apply join h
    intro r hr
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    exact unary (fun hi => hi)

theorem enlarged_entails (q : Question) : Entails enlarged q ↔ Entails theory q := by
  simp only [Entails,enlarged_models]

theorem enlarged_least (xs : List Nat) (i : Nat) :
    i ∈ (saturate enlarged xs).1.2 ↔ i ∈ (saturate theory xs).1.2 := by
  simp only [saturated_iff,enlarged_models]

/-- For this presentation, support places no constraint on a model
whose true claims lie among the thirty declared indices. -/
theorem enlarged_exact_iff (V : Interpretation) (hb : ∀ i, V i → i<30) :
    Exact enlarged V ↔ Models V theory := by
  refine ⟨fun h => (enlarged_models V).mp h.1,fun h => ⟨(enlarged_models V).mpr h,?_⟩⟩
  intro i hi
  refine ⟨([i],i),List.mem_append.mpr (.inr ?_),rfl,?_⟩
  · exact List.mem_map.mpr ⟨i,List.mem_range.mpr (hb i hi),rfl⟩
  · intro j hj
    obtain rfl := List.mem_singleton.mp hj
    exact hi

theorem enlarged_exact {m : Nat} (u v : Vec m) (P : Relation m) :
    Exact enlarged (holds u v P) := by
  apply (enlarged_exact_iff _ _).mpr (valid u v P)
  exact fun i hi => Nat.lt_of_not_ge (fun h => large_false h hi)

/-- The zero-dimensional chart with the empty incidence relation fails
the original marked test, yet the enlarged presentation supports it. -/
theorem presentation_control :
    Exact enlarged (holds (zeroVec 0) (zeroVec 0) orthogonal) ∧
    ¬ Exact theory (holds (zeroVec 0) (zeroVec 0) orthogonal) := by
  refine ⟨enlarged_exact _ _ _,fun h => ?_⟩
  have hm := ((exact_iff _ _ _).mp h).1.2
  change 1+(0 : Scalar)=0 at hm
  exact zero_ne_one (by grind only)

end Concise.NativeIncidenceClaims
