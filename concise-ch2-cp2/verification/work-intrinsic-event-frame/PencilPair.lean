import PencilPath

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 15000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.AngularRead
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast ClaudeModel.SixPhase
variable {F : Type} [Fld F] {S : F → Prop} {L : (F → F) → F} {a b c d x y z : F}

open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

variable {A : (Pt F → F) → F} {B : (P3 F → F) → F}

open CycleForms (kkMinus hhMinus)
open NativeIncidencePlane (Times)

/-- The negative chart convention returns zero at a pole only. -/
theorem negative_zero (x : F) : chartInv x = 𝟘 ↔ x = 𝟘 := by
  constructor
  · intro e
    rcases Fld.dec x 𝟘 with h|n
    · exact h
    rw [chartInv_nonzero n] at e
    have k := mulI n
    rw [e,mul_zero] at k
    exact (one_ne_zero k.symm).elim
  intro e
  rw [e,chartInv_zero]

/-- Both comparisons use the same mark. The negative comparison is
    the signed reciprocal returning the origin at a pole. -/
theorem across_dual (z : F) :
    across z = 𝟘 ↔
    ∀ u, Times Q pe pf (z,𝟘) (z,𝟘) u →
      Dual Q pe true pe u po ∨ Dual Q pe false u pe po := by
  have fold : kkMinus (up (z*z,𝟘)) (up pe) =
      (compactPoint (z*z,𝟘) (-𝟙,𝟘)).1 := by
    rw [reversed_axis]
    change cu (hhMinus _ _) = cu _
    exact congrArg cu (by xring [hhMinus,up,pe])
  have pos : Dual Q pe true pe (z*z,𝟘) po ↔
      (compactPoint pe (z*z,𝟘)).1 = 𝟘 := by
    refine (compact_graph F pe (z*z,𝟘) po).trans ?_
    change compactPoint pe (z*z,𝟘) = po ↔ _
    exact ⟨fun e => congrArg Prod.fst e,fun e => pair_eq e rfl⟩
  have neg : Dual Q pe false (z*z,𝟘) pe po ↔
      (compactPoint (z*z,𝟘) (-𝟙,𝟘)).1 = 𝟘 := by
    refine (chart_negative F (z*z,𝟘) pe po).trans ?_
    change (chartInv (kkMinus (up (z*z,𝟘)) (up pe)),𝟘) = po ↔ _
    rw [fold]
    refine Iff.trans ?_ (negative_zero _)
    exact ⟨fun e => congrArg Prod.fst e,fun e => pair_eq e rfl⟩
  unfold across
  constructor
  · intro h u prod
    obtain rfl := (model_times_iff z z u).mp prod
    rcases Fld.dec (compactPoint pe (z*z,𝟘)).1 𝟘 with e|n
    · exact .inl (pos.mpr e)
    exact .inr (neg.mpr (mul_cancel n (h.trans (mul_zero _).symm)))
  intro h
  rcases h _ (model_times z z) with p|q
  · rw [pos.mp p,zero_mul]
  rw [neg.mp q,mul_zero]

#print axioms negative_zero
#print axioms across_dual
end Concise.FieldModel.AngularRead
