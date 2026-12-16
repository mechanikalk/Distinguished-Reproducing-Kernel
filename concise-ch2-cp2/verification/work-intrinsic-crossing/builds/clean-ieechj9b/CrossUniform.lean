import CrossWord

/- Branches at zero are finite equalities of Gaussian codes. The
   remaining inputs use a fixed chord construction at two probes.
   No test of equality of arbitrary point representatives is used. -/
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l m j' p q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {d g k s : X}

theorem cross_zero_test (h : Three Q e f i) :
    ∃ test : Seed.Named Q e f i → Bool, ∀ a, test a=true ↔ Origin Q a.point := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  obtain ⟨o,ho⟩ := r.origin
  refine ⟨fun a => @decide _ (decide_form h (Form.ofCode a.code) Form.nil),?_⟩
  intro a
  letI := decide_form h (Form.ofCode a.code) Form.nil
  have same := Form.test h ((Form.at_code h).mpr a.label) (Form.zero h ho)
  have test {P : Prop} (d : Decidable P) : @decide P d = true ↔ P := by
    cases d with
    | isTrue yes => exact ⟨fun _ => yes,fun _ => rfl⟩
    | isFalse no => exact ⟨fun bad => Bool.noConfusion bad,fun good => (no good).elim⟩
  exact (test _).trans (same.symm.trans
    ⟨fun eq => eq.symm ▸ ho,fun g => p.zero_unique g ho⟩)

theorem crossing_shift (h : Three Q e f i) (op : Crossing Q B) : ShiftData Q e f i := by
  obtain ⟨g,k,add⟩ := chord_probes h op
  obtain ⟨test,correct⟩ := cross_zero_test h
  let output (a b : Seed.Named Q e f i) :=
    if test a then B b.point b.point else if test b then a.point else
      chordWord B g k a.point (B b.point b.point)
  refine ⟨output,?_⟩
  intro a b
  have mate := CrossAt.mate (op _ _) h (b.axis h)
  have p := h.ground.2.moves
  refine ⟨_,mate,(projective_plus h _ _ _).mpr ?_⟩
  unfold output
  split
  · rename_i ha
    have zero := (correct a).mp ha
    exact p.commute zero (p.plus_zero mate.2.1 zero)
  split
  · rename_i hb
    have zero := (correct b).mp hb
    exact p.plus_zero (a.axis h) ((op _ _).2.1 (fun t m => (zero t m).elim))
  · rename_i ha hb
    have ny : ¬ Origin Q b.point := fun z => hb ((correct b).mpr z)
    apply add _ _ (a.axis h) mate.2.1 (fun z => ha ((correct a).mpr z))
    rcases mate.2.2 with dead|hit
    · exact (ny dead.1).elim
    exact fun z => z _ ((h.symmetric _ _).mp hit)

theorem crossing_uniform (h : Three Q e f i) (op : Crossing Q B) : Uniform Q e f i :=
  (uniform_iff_shift h).mpr (crossing_shift h op)

theorem crossing_full (h : Three Q e f i) (op : Crossing Q B) : Basis.Full Q e f i :=
  cofinal_full h (Flow.uniform_sample h (crossing_uniform h op))

#print axioms cross_zero_test
#print axioms crossing_shift
#print axioms crossing_uniform
#print axioms crossing_full
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
