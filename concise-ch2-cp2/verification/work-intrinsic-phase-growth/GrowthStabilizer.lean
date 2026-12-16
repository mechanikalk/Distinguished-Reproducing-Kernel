import GrowthSymmetry

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.FieldModel.PhaseGrowth
open ClaudeModel ClaudeModel.Fld ClaudeModel.CycleForms
variable {F : Type} [Fld F]

/-- Reflection in the first axis removes the transverse component.
    Conjugation adjusted to fix z then fixes the remaining scalar. -/
theorem axial_stable {z : F} {y : Pt F} (nz : z ≠ 𝟘)
    (st : StableAt compactPoint negPoint (z,𝟘) y) :
    ∃ a : F, a† = a ∧ y = sm a (z,𝟘) := by
  have tables {a b u v : Pt F} (eq : h a b = h u v) :
      compactPoint a b = compactPoint u v ∧ negPoint a b = negPoint u v := by
    constructor
    · unfold compactPoint
      rw [eq]
    unfold negPoint kkMinus
    rw [hyperbolic_chart,hyperbolic_chart,eq]
  let flip := fun x : Pt F => (x.1,-x.2)
  have onto : ∀ x, ∃ w, flip w = x :=
    fun x => ⟨flip x,pair_eq rfl (neg_neg x.2)⟩
  have fix := st flip onto (pair_eq rfl neg_zero)
    (.inl fun a b => tables (by dsimp only [h,flip]; fring))
  have neg : -y.2 = y.2 := congrArg Prod.snd fix
  have zero : y.2 = 𝟘 := by
    apply mul_cancel two_ne
    calc
      _ = y.2 + y.2 := by fring [two]
      _ = _ := by rw [mul_zero]; exact (congrArg (fun u => u + y.2) neg.symm).trans (neg_add _)
  have d : det (z,𝟘) y = 𝟘 := by
    change z*y.2 + -(𝟘*y.1) = 𝟘
    rw [zero]
    fring
  obtain ⟨a,ay⟩ := dep (fun e => nz (congrArg Prod.fst e)) d
  refine ⟨a,?_,ay⟩
  let c := z * Fld.inv (z†)
  have cz : c*z† = z := by
    unfold c
    rw [mulA,mulC (Fld.inv z†),mulI (cj_ne nz),mul1]
  have cz' : c†*z = z† := by
    have k := congrArg Fld.conj cz
    rw [cjM,cjJ] at k
    exact k
  have unit : c*c† = 𝟙 := by
    apply mul_cancel nz
    calc
      _ = c*(c†*z) := by fring
      _ = _ := by rw [cz',cz,mul1]
  let rev := fun x : Pt F => (c*x.1†,x.2†)
  have onto' : ∀ x, ∃ w, rev w = x := by
    intro x
    refine ⟨rev x,pair_eq ?_ (cjJ x.2)⟩
    change c*(c*x.1†)† = x.1
    rw [cjM,cjJ,←mulA,unit,one_mul]
  have swap (b d : Pt F) : h (rev b) (rev d) = h d b := by
    calc
      _ = (c*c†)*(d.1*b.1†) + d.2*b.2† := by dsimp only [h,rev]; fring
      _ = _ := by rw [unit,one_mul]; rfl
  have fixed := st rev onto' (pair_eq cz cj0) (.inr fun b d => tables (swap b d))
  rw [ay] at fixed
  have line : c*(a*z)† = a*z := congrArg Prod.fst fixed
  apply mul_cancel nz
  calc
    _ = c*(a*z)† := by rw [cjM,mul_left_comm c,cz,mulC]
    _ = _ := line.trans (mulC _ _)

#print axioms axial_stable
end Concise.FieldModel.PhaseGrowth
