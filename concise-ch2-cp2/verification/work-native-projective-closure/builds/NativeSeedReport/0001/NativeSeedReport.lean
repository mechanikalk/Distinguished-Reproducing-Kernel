import NativeSeedComplete

/-! The facts added to the supported propositions, including the
precise conditions still needed by the orbit and limit arguments. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l m : X}

open Seed
open Projective (Mark exponent)

structure SeedReport (Q : X → X → Prop) (e f i : X) : Prop where
  prior : FrameReport Q e f i
  geometry : Geometric Q e f i
  limits : Limits Q e f i
  readings : Recovery Q e f
  clear : Clear Q e
  powers : ∀ a x, Radial Q e a → Mark Q e x → AxisValue Q e (exponent Q e a x)
  comparison : ∀ (n : Nat) x, Numeral Q e f n x → ∀ a z,
    exponent Q e a x z ↔ Projective.power Q e a n z
  recursion : ∀ v : X, ∀ act : X → X → X → Prop, ∃ R, Projective.RecEquations Q e v act R
  sides : ∀ s, Completed (Dual Q e s) ∧ (Pole (Dual Q e s) ↔ s=false) ∧
    ∀ x y z, Dual Q e s x y z ↔ KernelGraph Q e f s x y z
  movement : Directions Q e → Directed Q e f i ∧ StableEquality X
  program : Uniform Q e f i ↔ Interpreter Q e i
  definite : Interpreter Q e i → ∀ x a, Projective.pairing Q e x x a → (Origin Q a ↔ Origin Q x)
  actions : ∀ K, RealizesKernel Q e f i K →
    (MatchingSamples K ↔ AllOrbits K) ∧ (AllOrbits K ↔ ReachedStep Q e f i) ∧
    (MarkedOrbits K ↔ MarkNorms Q e f) ∧
    (Interpreter Q e i → MarkedOrbits K ∧
      ∀ x y, (∃ S, TableAction K S ∧ S x y) ↔ Matched K x y) ∧
    (MatchingSamples K → Projective.CompleteReadings Q e)
  total : Directions Q e → Interpreter Q e i → Projective.CompleteReadings Q e ∧
    TripleDefinite Q e f ∧ ∀ x y, Q x y ↔ MeasuredEdges (Projective.metric Q e true) x y

theorem seed_report (h : Three Q e f i) : SeedReport Q e f i := by
  have p := panel_of_three h
  have clean : NoReturn Q e := no_return h
  have directed (d : Directions Q e) := directed_iff.mpr ⟨p,d⟩
  refine ⟨frame_report h,geometric_iff.mpr p,limits h,p.recover,p.clear_iff.mpr clean,
    p.return_iff_values.mp clean,fun _ _ num => Projective.exponent_at h num,
    p.return_iff_recursion.mp clean,?_,fun d => ⟨directed d,(directed d).stable⟩,
    uniform_iff_interpreter h,?_,?_,fun d => (directed d).readings (limits h)⟩
  · intro b
    obtain ⟨c,tag⟩ := complete_of_dual h b (fun _ _ _ => Iff.rfl)
    exact ⟨c,tag,p.dual_iff b⟩
  · intro act x a pair
    exact uniform_definite h ((uniform_iff_interpreter h).mpr act) ((p.pairing_iff _ _ _).mp pair)
  · intro K g
    exact ⟨samples_all g,reach_iff g,marked_iff g,interpreter_orbits g,
      fun samples => column_complete h ((samples_iff g).mp samples)⟩

#print axioms seed_report
end Concise.NativeIncidenceDiagram.LocalBook.Profile
