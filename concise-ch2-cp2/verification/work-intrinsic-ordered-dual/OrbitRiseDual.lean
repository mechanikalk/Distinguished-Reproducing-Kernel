import AxisModel
import OrbitRiseCycle

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.OrbitCases
open ClaudeModel ClaudeModel.Fld ClaudeModel.CycleForms
open NativeIncidencePlane (Origin)
open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed Continuity OrbitPlane OrbitPlane.Polar
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Probes MotionTest Temperature Release PhaseGrowth

open ReversalAxis OrbitGrowth ScriptCheck
open OrbitTest SymmetryTest RankTest ReflectionTest MotionTest



variable {F : Type} [Fld F]

/-- On the spatial block, fix the second direction and the input.
    The mixed identity then forces all directions and all products. -/
theorem mixed_probe (d : Pt F → Pt F) :
    (∀ v, (compact (d v) (boost pe (𝟘,pe))).2 = (boost v (compact (d pe) (𝟘,pe))).2) ↔
    ∃ c : F, c† = -c ∧ ∀ v, d v = sm c v := by
  constructor
  · intro probe
    let c := -(h pe (d pe))
    have all (v : Pt F) : d v = sm c v := by
      have test : sm (h pe pe) (d v) = sm c v := probe v
      rw [h_pe] at test
      change sm 𝟙 (d v) = _ at test
      unfold sm at test
      rw [one_mul,one_mul] at test
      exact test
    have sa : c = -c† := by
      calc
        c = -(h pe (d pe)) := rfl
        _ = -c† := by rw [all pe,h_sm_right,h_pe]; exact congrArg Neg.neg (mul1 _)
    exact ⟨c,(neg_neg _).symm.trans (congrArg Neg.neg sa.symm),all⟩
  intro h v
  exact congrArg Prod.snd ((shift_iff d).mpr h v pe (𝟘,pe))

/-- Read only the first coordinate after four compact applications.
    Skewness and anisotropy eliminate the spurious square +1. -/
theorem pole_test {c : F} (sk : c† = -c) :
    let C := compact (sm c pe)
    (C (C (C (C (𝟙,po))))).1 = 𝟙 ↔ c*c = -𝟙 := by
  intro C
  have value : (C (C (C (C (𝟙,po))))).1 = (c*c)*(c*c) := by
    let v := sm c pe
    change -(h (sm (-(h (sm 𝟙 v) v)) v) v) = _
    rw [h_sm_left,h_sm_left,one_mul,neg_mul,neg_neg]
    unfold v
    rw [h_sm_left,h_sm_right,h_pe]
    change (c*(c†*𝟙))*(c*(c†*𝟙)) = _
    rw [mul1,sk,mul_neg,neg_mul,mul_neg,neg_neg]
  rw [value]
  constructor
  · intro h
    rcases SixPhase.square_cases (h.trans (one_mul 𝟙).symm) with yes|yes
    · have bad : c*c† + 𝟙*𝟙† = 𝟘 := by rw [sk,mul_neg,yes,cj1,one_mul,neg_add]
      exact False.elim (Fld.one_ne_zero (Fld.aniso c _ bad).2)
    exact yes
  intro h
  rw [h,neg_mul,mul_neg,one_mul,neg_neg]

/-- The two probes jointly recover every compact comparison and the
    mixed identity. Neither presupposes linearity of the direction map. -/
theorem dual_iff (d : Pt F → Pt F) :
    let C := compact (d pe)
    ((∀ v, (compact (d v) (boost pe (𝟘,pe))).2 = (boost v (C (𝟘,pe))).2) ∧
      (C (C (C (C (𝟙,po))))).1 = 𝟙) ↔ CycleForms.Compatible d := by
  intro C
  apply Iff.trans _ (exact_iff d).symm
  constructor
  · rintro ⟨mixed,cycle⟩
    obtain ⟨c,sk,all⟩ := (mixed_probe d).mp mixed
    unfold C at cycle
    rw [all pe] at cycle
    exact ⟨c,(pole_test sk).mp cycle,sk,all⟩
  rintro ⟨c,sq,sk,all⟩
  refine ⟨(mixed_probe d).mpr ⟨c,sk,all⟩,?_⟩
  unfold C
  rw [all pe]
  exact (pole_test sk).mpr sq

/-- The common scale linking the two generators now has order four.
    Relative to the signed form the adjoint signs are reversed. -/
theorem dual_operators (d : Pt F → Pt F)
    (mixed : ∀ v, (compact (d v) (boost pe (𝟘,pe))).2 = (boost v (compact (d pe) (𝟘,pe))).2)
    (path : let C := compact (d pe); (C (C (C (C (𝟙,po))))).1 = 𝟙) :
    (∀ (v : Pt F) x y, hh (boost v x) y = hh x (boost v y)) ∧
    (∀ (v : Pt F) x y, hh (compact (d v) x) y = -hh x (compact (d v) y)) ∧
    (∀ (v : Pt F) x y, hhMinus (boost v x) y = -hhMinus x (boost v y)) ∧
    (∀ (v : Pt F) x y, hhMinus (compact (d v) x) y = hhMinus x (compact (d v) y)) ∧
    (∀ v w, compactPoint (d v) (d w) = compactPoint v w) ∧
    (∀ u v w z x, compact (d u) (compact (d v) (compact (d w) (compact (d z) x))) =
      boost u (boost v (boost w (boost z x)))) ∧
    ∃ J : P3 F → P3 F, (∀ x, J (J x) = act (-𝟙) x) ∧
      (∀ v x, J (boost v x) = boost v (J x)) ∧
      (∀ v x, compact (d v) x = J (boost v x)) ∧ ∀ x y, hh (J x) y = -hh x (J y) := by
  have good := (dual_iff d).mp ⟨mixed,path⟩
  exact ⟨boost_self,fun _ => compact_skew _,boost_skew_minus,fun _ => compact_self_minus _,
    good.2,four_products good,central_operator d good⟩

#print axioms mixed_probe
#print axioms pole_test
#print axioms dual_iff
#print axioms dual_operators
end Concise.FieldModel.OrbitCases
