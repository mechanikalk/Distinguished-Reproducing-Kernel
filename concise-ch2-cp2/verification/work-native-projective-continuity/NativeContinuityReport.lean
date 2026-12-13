import NativeContinuityReturnTable

/-! Return the closure proofs and the hypotheses for every
orientation to the report read by each supported level. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed Direction
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l m : X}

open Generation Continuity

structure ContinuityReport (Q : X → X → Prop) (e f i : X) : Prop where
  prior : GenerationReport Q e f i
  inputs : Sweep Q e → Generator Q e i ∧ Cover Q e ∧ Settled Q e
  constant : Sweep Q e → ∀ j k, Generator Q e j → Generator Q e k → Q j k →
    (Retains Q e j k ↔ Stable Q e)
  feedback : Sweep Q e → Filled Q e ∧ Stable Q e ∧ Continuity.Separated Q e f
  closure : Sweep Q e → (Flow.GraphClosed Q e i ↔ Flow.TableLimits Q e f i) ∧
    (Basis.SelectedLimits Q e f i ↔ Finish Q e i ∧ Continuity.Separated Q e f)
  orientation : Sweep Q e → ∀ j, Generator Q e j →
    Basis.Intrinsic Q e f j ∧ ∀ U x, Basis.Run Q e i U x ↔ Basis.Run Q e j U x
  read : Sweep Q e → ∀ A, Produced Q e A →
    (∀ j, Equator A j ↔ Generator Q e j) ∧ ∀ b, Reproducing (Flow.Signed A b)

theorem continuity_report (h : Three Q e f i) : ContinuityReport Q e f i := by
  have prev := generation_report h
  have initial := prev.prior.prior.initial
  have t := initial.turning
  have move (s : Sweep Q e) := prev.prior.mobile.mpr (prev.prior.sweep.mp s)
  have cover (s : Sweep Q e) := (cover_iff (move s) t).mpr initial.cover
  have settled (s : Sweep Q e) := (settled_iff (move s) t).mpr initial.limits
  refine ⟨prev,fun s => ⟨(generator_iff (move s)).mpr t,cover s,settled s⟩,
    fun s _ _ => Continuity.probe_iff (move s),?_,?_,?_,?_⟩
  · intro s
    exact ⟨settled_filled (move s) (settled s),settled_stable (move s) (settled s),
      settled_separated (move s) (settled s) t⟩
  · exact fun s => ⟨Continuity.graph_iff (move s) t,limit_iff (move s) t⟩
  · intro s j g
    have c := generator_basis (move s) (cover s) (settled s) g
    exact ⟨c,fun _ _ => run_iff t c.turning⟩
  · intro s A a
    have ch := (produced_iff (move s).panel).mp a
    exact ⟨fun _ => (generator_reading (move s) ch).symm,
      fun b => reproducing_iff.mpr ((prev.read s A a).2.2 b)⟩

#print axioms continuity_report
end Concise.NativeIncidenceDiagram.LocalBook.Profile
