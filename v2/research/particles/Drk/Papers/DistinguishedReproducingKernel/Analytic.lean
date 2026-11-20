import Drk.Papers.DistinguishedReproducingKernel.Closure
import Mathlib.Topology.Separation.Hausdorff

/-! Paper-copy analytic interface: allowed presentation values, pointwise
stability, and identification with the same partial action. Structures and
definitions are retained verbatim; unused analytic audit branches are omitted. -/

namespace Drk.DRK.Analytic
open Filter Topology

universe u v w

/-- A fixed family of normalized outputs for each presentation of an input. -/
-- Review role: SUPPORT | Analytic.Presentations
structure Presentations (State : Type u) (Y : Type v) (I : Type w) where
  presentation : State → Type u
  nonempty : ∀ s, Nonempty (presentation s)
  value : (s : State) → presentation s → I → Y

namespace Presentations

variable {State : Type u} {Y : Type v} {I : Type w} [TopologicalSpace Y]
    (A : Presentations State Y I) (l : Filter I)

-- Review role: SUPPORT | Analytic.StableAt
def StableAt (s : State) (y : Y) : Prop :=
  ∀ p : A.presentation s, Tendsto (A.value s p) l (𝓝 y)

end Presentations

section Closure

variable {Kernel : Type v} {State : Type u} {I : Type w} [Zero Kernel]
    [TopologicalSpace (Kernel × State)]
    (A : Presentations State (Kernel × State) I) (l : Filter I)
    (P : ClosureProposal Kernel State)

/-- Explicit link to the same action, not evidence of intrinsic generation. -/
-- Review role: BRIDGE | Analytic.Realizes
def Realizes : Prop :=
  ∀ s output, P.action s = some output ↔ A.StableAt l s output

end Closure

end Drk.DRK.Analytic
