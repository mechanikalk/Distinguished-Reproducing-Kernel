import StreamModels

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.SectionGlue
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast ClaudeModel.SixPhase
variable {F : Type} [Fld F] {A : (Pt F → F) → F}

/-- Both factors are evaluated at the same sample index, with possibly
    different maps into the chart. -/
def route (A : (Pt F → F) → F) (d e : Pt F → Pt F) (x y : Pt F) :=
  A (fun z => (compactPoint x (d z)).1 * (compactPoint (e z) y).1)

theorem route_positive (pos : Design.Positive A) (d : Pt F → Pt F) :
    Design.Positive (fun f => A (fun z => f (d z))) := by
  intro S pt add sc
  exact pos (fun B => S (fun f => B (fun z => f (d z))))
    (fun x => pt (d x)) (fun _ _ l r => add _ _ l r) (fun c _ m => sc c _ m)

/-- Move the maps onto the outer arguments by adjunction. The original
    average law applies without any invariance assumption on the samples. -/
theorem route_formula (pos : Design.Positive A) (law : Design.AverageLaw compactPoint A)
    (a b : F) (x y : Pt F) :
    route A (sm a) (sm b) x y = cu (𝟙 + (a†*b)*h x y) := by
  unfold route
  refine (Design.respects pos _ _ ?_).trans
    ((congrArg Prod.fst (law (sm a† x) (sm b† y))).symm.trans ?_)
  · intro z
    change cu (𝟙+h x (sm a z)) * cu (𝟙+h (sm b z) y) =
      cu (𝟙+h (sm a† x) z) * cu (𝟙+h z (sm b† y))
    rw [h_sm_right,h_sm_left,h_sm_left,h_sm_right,cjJ]
  change cu (𝟙+h (sm a† x) (sm b† y)) = _
  rw [h_sm_left,h_sm_right,cjJ,mulA]

/-- The comparison with the opposite mark already detects the full
    condition for exact reproduction. Only the zero fibre of the cubic is used. -/
theorem route_reproduces (pos : Design.Positive A) (law : Design.AverageLaw compactPoint A)
    (a b : F) :
    (∀ x y, route A (sm a) (sm b) x y = (compactPoint x y).1) ↔ a†*b = 𝟙 := by
  constructor
  · intro keep
    have probe : h (pe : Pt F) (sm (-𝟙) pe) = -𝟙 := by
      rw [h_sm_right,h_pe,cjN,cj1]
      exact mul1 _
    have hit := keep pe (sm (-𝟙) pe)
    rw [route_formula pos law] at hit
    change cu (𝟙 + (a†*b)*h pe (sm (-𝟙) pe)) = cu (𝟙+h pe (sm (-𝟙) pe)) at hit
    rw [probe,mul_neg,mul1,addN,show cu (𝟘 : F) = 𝟘 by rw [cu,zero_mul,zero_mul]] at hit
    rcases Fld.dec (𝟙 + -(a†*b)) 𝟘 with z|nz
    · exact neg_inj (neg_unique z)
    exact (mul_ne (mul_ne nz nz) nz hit).elim
  intro eq x y
  rw [route_formula pos law,eq,one_mul]
  rfl

/-- When the two maps agree the routed average is itself a positive
    chart average. Its reproduction law detects precisely the unit norm. -/
theorem route_single_iff (pos : Design.Positive A) (law : Design.AverageLaw compactPoint A)
    (a : F) :
    Design.AverageLaw compactPoint (fun f => A (fun z => f (sm a z))) ↔ a†*a = 𝟙 := by
  refine Iff.trans ?_ (route_reproduces pos law a a)
  exact ⟨fun rep x y => (congrArg Prod.fst (rep x y)).symm,
    fun rep x y => pair_eq (rep x y).symm rfl⟩

#print axioms route
#print axioms route_positive
#print axioms route_formula
#print axioms route_reproduces
#print axioms route_single_iff
end Concise.FieldModel.SectionGlue
