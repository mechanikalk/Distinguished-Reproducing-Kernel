import NativeIncidenceHeightHigh
import NativeIncidenceHeightLow
import NativeIncidenceHeightDual
import NativeIncidenceHeightProject
import NativeIncidenceHeightDimension

/-! Recovery from the simultaneous conditions. Separate the tests on the input from the conclusions about the constructed output. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times Corner Grid)
open PencilMoves (zero_axis)

variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i x y q s t u v a b r z w k n j l d : X}
variable {M N D T S : X → X → Prop}

open NativeIncidenceDiagram (Box)

theorem OrbitSource.height_unique (s : OrbitSource K e f o) (t : OrbitSource L e i k)
    (a : Equivalent (Links K) (Links L)) (r : WithinHeight L) (l : FillsHeight L) :
    Agree L (HeightTable K) :=
  fun x y z => (t.height_sufficient r l x y z).trans (s.incidence_same t a x y z).symm

theorem joint_height_recovery (p : ProbeFrame K e f o) (d : DistinctAxis (Links K) e)
    (n : ¬ Box (Links K)) (g : PathEquation K e f o (K e e))
    (cap : WithinHeight K) (full : FillsHeight K) :
    IntrinsicChart K e f o ∧ Agree K (HeightTable K) ∧
    Equivalent (Links K) (Links (HeightTable K)) ∧
    Agree (HeightTable (HeightTable K)) (HeightTable K) ∧
    (∀ L i k, OrbitSource L e i k → Equivalent (Links K) (Links L) →
      WithinHeight L → FillsHeight L → Agree L K) ∧
    VerifiedBit K (Agree K (HeightTable K)) ∧ VerifiedBit K (WithinHeight K ∧ FillsHeight K) := by
  have s := p.source_of_no_box g d n
  have a := s.height_sufficient cap full
  refine ⟨s.intrinsic_chart,a,s.height_links,s.incidence_repeat,?_,
    (s.verified _).mpr a,(s.verified _).mpr ⟨cap,full⟩⟩
  intro L i k t eq r l x y z
  exact (s.height_unique t eq r l x y z).trans (a x y z).symm

/- The source needs neither height test to construct a table that verifies all six
   conditions, its own fixed point equation and the truth rule it uses. -/
theorem OrbitSource.output_readback (s : OrbitSource K e f o) :
    let T := HeightTable K
    VerifiedBit T (ProbeFrame T e f o ∧ DistinctAxis (Links T) e ∧ ¬ Box (Links T) ∧
      PathEquation T e f o (T e e) ∧ WithinHeight T ∧ FillsHeight T) ∧
    VerifiedBit T (Agree T (HeightTable T)) ∧ VerifiedBit T (∀ P : Prop, VerifiedBit T P ↔ P) := by
  have r := s.height_output
  have v := r.source.verified
  exact ⟨(v _).mpr (joint_height_iff.mpr r),(v _).mpr (r.source.height_iff.mpr r),(v _).mpr v⟩

theorem OrbitSource.independent_bounds (s : OrbitSource K e f o) :
    (∃ L, OrbitSource L e f o ∧ Equivalent (Links K) (Links L) ∧
      (∀ D, (Transport K D ↔ Transport L D) ∧ (Coupled K D ↔ Coupled L D)) ∧
      (∀ M N, LinkedPair K M N ↔ LinkedPair L M N) ∧
      WithinHeight L ∧ ¬ FillsHeight L ∧ ¬ ReturnsAt L e f o) ∧
    (∃ L, OrbitSource L e f o ∧ Equivalent (Links K) (Links L) ∧
      (∀ D, (Transport K D ↔ Transport L D) ∧ (Coupled K D ↔ Coupled L D)) ∧
      (∀ M N, LinkedPair K M N ↔ LinkedPair L M N) ∧
      FillsHeight L ∧ ¬ WithinHeight L ∧ ¬ ReturnsAt L e f o) := by
  constructor
  · obtain ⟨L,t,a,l,r⟩ := low_source s.diagonal.tests
    exact ⟨L,t,a,s.same_symmetries t a,s.same_pairs t a,l,r,fun h => r (t.bounds_iff.mpr h).2⟩
  obtain ⟨L,t,a,l,r⟩ := high_source s.diagonal.tests
  exact ⟨L,t,a,s.same_symmetries t a,s.same_pairs t a,l,r,fun h => r (t.bounds_iff.mpr h).1⟩

#print axioms OrbitSource.height_unique
#print axioms joint_height_recovery
#print axioms OrbitSource.output_readback
#print axioms OrbitSource.independent_bounds
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
