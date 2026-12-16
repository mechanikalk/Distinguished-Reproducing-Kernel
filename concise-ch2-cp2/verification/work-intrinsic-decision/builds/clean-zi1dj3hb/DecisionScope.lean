import DecisionGeometry
import DecisionRepair

/- Exact reductions of global existence and the bit decision. Here every
   binary stream is external. No infinite family of point choices is used. -/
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
open NativeIncidencePlane (Numeral)
open PencilMoves (drawn_axis product_axis)

theorem repaired_source_exists_iff :
    (∃ (X : Type) (K : X → X → X → Prop), WholeComparison K ∧
      ∃ Q e f i, RealizesKernel Q e f i K) ↔
    ∃ (X : Type) (L : X → X → X → Prop) (e f o i : X),
      OrbitSource L e f o ∧ TwinRepresentative (Links L) e f ∧ Restore (meaning (Links L) e f i) 1 := by
  constructor
  · rintro ⟨X,K,w,Q,e,f,i,g⟩
    obtain ⟨o,r,_⟩ := realization_marks w g
    have h := transfer_three g.1 (realizes_links g)
    have t := (restore_grid_tests_iff r.source.diagonal.tests).mp (solution_projects.mpr h.membership)
    exact ⟨X,K,e,f,o,i,r.source,t.2,t.1⟩
  rintro ⟨X,L,e,f,o,i,s,t,grid⟩
  have eq := (restore_grid_source_iff s t).mp grid
  have h := transfer_three eq.geometry s.height_links
  exact ⟨X,_,datum_full s.height_output.datum,_,e,f,i,(realization_iff_three s.height_output).mpr h⟩

theorem grid_return_decision (s : OrbitSource K e f o) (twin : TwinRepresentative (Links K) e f)
    (grid : Restore (meaning (Links K) e f i) 1) :
    let P := Links K
    CoordinateRecovery P e f o i ∧ CompactMetric P e f ∧
    VerifiedBit K (InfiniteEquation (unionMeaning P e f i)) ∧
    VerifiedBit K (∀ bits : Nat → Bool, (∀ n, bits n = false) ∨ ¬ (∀ n, bits n = false)) ∧
    VerifiedBit K (∀ bits : Nat → Bool, ∃ x, ReadsBit K (∀ n, bits n = false) x ∧
      ∀ y, ReadsBit K (∀ n, bits n = false) y → y=x) := by
  have eq := (restore_grid_source_iff s twin).mp grid
  have sw := s.site.2.2.sweep
  have wl := sweep_wlpo eq.geometry sw
  refine ⟨restore_grid_selects s twin grid,sweep_metric eq.geometry sw,
    (s.verified _).mpr eq,(s.verified _).mpr wl,(s.verified _).mpr ?_⟩
  intro bits
  obtain ⟨x,read⟩ := (s.readable _).mpr (wl bits)
  exact ⟨x,read,fun _ a => s.unique_bit a read⟩

theorem binary_readability_iff (s : OrbitSource K e f o) :
    (∀ bits : Nat → Bool, ∃ x, ReadsBit K (∀ n, bits n = false) x) ↔
    ∀ bits : Nat → Bool, (∀ n, bits n = false) ∨ ¬ (∀ n, bits n = false) :=
  ⟨fun read bits => (s.readable _).mp (read bits),fun wl bits => (s.readable _).mpr (wl bits)⟩

/-- A finite prefix, even one chosen at the all-zero input, cannot
    determine the output. This concerns the input bits, not equality
    of arbitrary point representatives. -/
theorem finite_prefix_obstruction (s : OrbitSource K e f o) (N : Nat) :
    ∃ u v : Nat → Bool, (∀ n, n < N → u n = v n) ∧
      ReadsBit K (∀ n, u n = false) e ∧ ReadsBit K (∀ n, v n = false) o ∧ e ≠ o := by
  let u : Nat → Bool := fun _ => false
  let v : Nat → Bool := fun n => if n=N then true else false
  refine ⟨u,v,?_,(s.read_bit _ _).mpr ((s.bits.one _).mpr fun _ => rfl),
    (s.read_bit _ _).mpr ((s.bits.zero _).mpr ?_),fun eq => s.bits.1 eq.symm⟩
  · intro n lt
    exact (if_neg (Nat.ne_of_lt lt)).symm
  · intro h
    have eq : (if N=N then true else false) = false := h N
    rw [if_pos rfl] at eq
    exact Bool.noConfusion eq

theorem no_continuous_bit_selector (s : OrbitSource K e f o) (read : (Nat → Bool) → X)
    (ok : ∀ bits, ReadsBit K (∀ n, bits n = false) (read bits)) :
    ¬ ∀ u, ∃ N, ∀ v, (∀ n, n<N → u n=v n) → read u=read v := by
  intro cont
  obtain ⟨N,c⟩ := cont (fun _ => false)
  obtain ⟨u,v,agree,one,zero,ne⟩ := finite_prefix_obstruction s N
  have all := one.2.mpr ((s.unit_only _).mpr rfl)
  have same := c v (fun n lt => (all n).symm.trans (agree n lt))
  have e0 := s.unique_bit (ok (fun _ => false))
    ((s.read_bit _ _).mpr ((s.bits.one _).mpr fun _ => rfl))
  exact ne (e0.symm.trans (same.trans (s.unique_bit (ok v) zero)))

#print axioms repaired_source_exists_iff
#print axioms grid_return_decision
#print axioms binary_readability_iff
#print axioms finite_prefix_obstruction
#print axioms no_continuous_bit_selector
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
