import AngularMetric

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.AngularRead
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast ClaudeModel.SixPhase
variable {F : Type} [Fld F] {S : F → Prop} {L : (F → F) → F} {a b c d x y z : F}

open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

/-- Only values of the recovered spread on S participate in composition. -/
theorem row_compose (p : Sampled S L) (u : ∀ z, S z → z*z† = 𝟙)
    {T : F → F → F}
    (read : ∀ x, S x → ∀ y, S y →
      RowSpread Q pe pf po (x*x,𝟘) (y*y,𝟘) (T x y,𝟘)) (sx : S x) (sy : S y) :
    (L (fun z => T x z * T z y) = T x y * L (fun z => T x z)) ↔
    (L (fun z => projectionSquare x z * projectionSquare z y) =
      projectionSquare x y * L (fun z => projectionSquare x z)) := by
  have convert (a : F) (sa : S a) (b : F) (sb : S b) :=
    (spread_graph (u a sa) (u b sb) _).mp (read a sa b sb)
  have massRow : L (fun z => projectionSquare x z) = four * L (fun z => T x z) :=
    (agree p _ _ (fun z sz => convert x sx z sz)).trans (scale p four (fun z => T x z))
  have prod : L (fun z => projectionSquare x z * projectionSquare z y) =
      (four*four)*L (fun z => T x z * T z y) := by
    refine (agree p _ _ ?_).trans (scale p _ (fun z => T x z * T z y))
    intro z sz
    rw [convert x sx z sz,convert z sz y sy]
    xring
  rw [prod,massRow,convert x sx y sy,
    show four*T x y*(four*L (fun z => T x z)) =
      four*four*(T x y*L (fun z => T x z)) by xring]
  have nf : (four : F) ≠ 𝟘 := mul_ne two_ne two_ne
  exact ⟨congrArg (fun t : F => four*four*t),mul_cancel (mul_ne nf nf)⟩

theorem all_fourth_iff (p : Sampled S L) (h : Angular L) (u : ∀ z, S z → z*z† = 𝟙) :
    (∀ x, S x → ∀ y, S y → (y*y)*(y*y) = (x*x)*(x*x)) ↔
    (∃ a b c d, ∀ z, S z → z† = a + b*z + c*(z*z) + d*cu z) := by
  obtain ⟨x,sx⟩ := inhabited p h
  exact ⟨fun eq => interpolate p h u (eq x sx) (fun z => z†),
    fun ⟨_,_,_,_,r⟩ => adjoint_common p h u r⟩

theorem row_diagonal_iff (p : Sampled S L) (h : Angular L) (u : ∀ z, S z → z*z† = 𝟙) :
    (∃ T : F → F → F,
      (∀ x, S x → ∀ y, S y → RowSpread Q pe pf po (x*x,𝟘) (y*y,𝟘) (T x y,𝟘)) ∧
      ∀ x, S x → L (fun z => T x z * T z x) = T x x * L (fun z => T x z)) ↔
    (∃ a b c d, ∀ z, S z → z† = a + b*z + c*(z*z) + d*cu z) := by
  refine Iff.trans ?_ ((projection_iff p h u).trans (all_fourth_iff p h u))
  constructor
  · rintro ⟨T,read,ret⟩ x sx
    exact (row_compose p u read sx sx).mp (ret x sx)
  intro diag
  let T := fun x y : F => projectionSquare x y * inv four
  have read : ∀ x, S x → ∀ y, S y → RowSpread Q pe pf po (x*x,𝟘) (y*y,𝟘) (T x y,𝟘) :=
    fun x sx y sy => ((axial_projective (u x sx) (u y sy)).1 _).mpr rfl
  exact ⟨T,read,fun x sx => (row_compose p u read sx sx).mpr (diag x sx)⟩

#print axioms row_compose
#print axioms all_fourth_iff
#print axioms row_diagonal_iff
end Concise.FieldModel.AngularRead
