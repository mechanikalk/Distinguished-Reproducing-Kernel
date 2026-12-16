import GrowthCells

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.FieldModel.Modulus
open ClaudeModel ClaudeModel.Fld
open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidenceDiagram.LocalBook.Profile.Seed
variable {F : Type} [Fld F] {i : Pt F}

/-- The radial neighbour of a nonzero point is the negative conjugate
    reciprocal. The chart convention fixes zero. -/
theorem model_mate (b : F) : Mate Q pe (b,𝟘) (-((chartInv b)†),𝟘) := by
  refine ⟨model_axis _,model_axis _,?_⟩
  rcases Fld.dec b 𝟘 with zero|live
  · rw [zero,chartInv_zero,cj0,neg_zero]
    exact .inl ⟨origin_iff'.mpr rfl,origin_iff'.mpr rfl⟩
  right
  change b*(-((chartInv b)†))† + 𝟘*𝟘† = -𝟙
  rw [cjN,cjJ,chartInv_nonzero live,mul_neg,mulI live,zero_mul,add0]

/-- Executable addition and radial polarity assemble all the named
    points of a code stream without choosing its entries. -/
theorem model_uniform (h : Three (Q (F:=F)) pe pf i) : Uniform Q pe pf i := by
  apply (uniform_iff_shift h).mpr
  refine ⟨fun x y => (x.point.1 + -((chartInv y.point.1)†),𝟘),?_⟩
  intro x y
  obtain ⟨a,xa⟩ := (model_axis_iff _).mp (x.axis h)
  obtain ⟨b,yb⟩ := (model_axis_iff _).mp (y.axis h)
  dsimp only
  rw [xa,yb]
  exact ⟨_,model_mate b,(projective_plus h _ _ _).mpr (model_plus a _)⟩

theorem model_full (h : Three (Q (F:=F)) pe pf i) : Basis.Full Q pe pf i :=
  Basis.full_iff.mpr (Flow.ready_iff.mpr
    ⟨h,(Flow.graph_iff h).mpr (Flow.uniform_continuity h (model_uniform h))⟩)

#print axioms model_mate
#print axioms model_uniform
#print axioms model_full
end Concise.FieldModel.Modulus
