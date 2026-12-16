import ExtendMix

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
variable {Y : Type} {R : Y → Y → Prop} {l j' q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {k s : X}

namespace ExtensionTest
open SymmetryTest
open RankTest
open MotionTest
open ReflectionTest
open Marks
open Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

open OrbitTest

/- Compare synchronized motions at a finite mark with the table formed
   from separately persistent left and right assignments. -/
def PrefixRedo (K : X → X → X → Prop) (e : X) (U : X → X → Prop) (k x y z : X) :=
  ∃ c M N a b, Pass K e U c k M N ∧ M x a ∧ N y b ∧ K a b z

theorem finite_redo (r : ReturnsAt K e f o) (run : AxisRun (Links K) e U)
    (mk : Mark (Links K) e k) : Agree K (PrefixRedo K e U k) := by
  intro x y z
  constructor
  · intro hit
    obtain ⟨c,M,N,_,g⟩ := prefix_pass r run mk
    obtain ⟨a,ma⟩ := g.1.1.1 x
    obtain ⟨b,nb⟩ := g.1.2.1.1 y
    exact ⟨c,M,N,a,b,g,ma,nb,(g.1.2.2 ma nb z).1.mp hit⟩
  rintro ⟨_,_,_,_,_,g,ma,nb,h⟩
  exact (g.1.2.2 ma nb z).1.mpr h

theorem all_prefixes (r : ReturnsAt K e f o) (run : AxisRun (Links K) e U) :
    K x y z ↔ ∀ k, Mark (Links K) e k → PrefixRedo K e U k x y z :=
  ⟨fun h _ mk => (finite_redo r run mk x y z).mp h,
   fun h => (finite_redo r run (.zero r.spine.origin) x y z).mpr (h o (.zero r.spine.origin))⟩

/- A meeting supplies one common offset and one pair of motions
   reproducing every cell and passing through every finite mark. -/
theorem fixed_prefixes (r : ReturnsAt K e f o) (run : AxisRun (Links K) e U)
    (hit : Intersects (Links K) e U t) :
    ∃ c M N, (c=o ∨ c=e) ∧ (∀ k, Mark (Links K) e k → Pass K e U c k M N) ∧
      ∀ x y z, K x y z ↔ ∃ a b, M x a ∧ N y b ∧ K a b z := by
  have d := r.source.diagonal.tests
  obtain ⟨c,a,M,N,offset,g,me,add⟩ := can_shift r (Escape.run_radial d ((axis_run d).mp run) hit)
  refine ⟨c,M,N,offset,fun _ _ => ⟨g,t,a,me,add,fun j mj _ => hit j mj⟩,?_⟩
  intro x y z
  constructor
  · intro v
    obtain ⟨u,m⟩ := g.1.1 x
    obtain ⟨w,n⟩ := g.2.1.1 y
    exact ⟨u,w,m,n,(g.2.2 m n z).1.mp v⟩
  rintro ⟨_,_,m,n,v⟩
  exact (g.2.2 m n z).1.mpr v

/- One persistent cell with either input away from the origin forces a
   common offset and pair for the full table, including both origins. -/
theorem one_to_all (r : ReturnsAt K e f o) (run : AxisRun (Links K) e U)
    (live : ¬ Origin (Links K) x ∨ ¬ Origin (Links K) y) (v : Redo K e U x y z) :
    ∃ c M N, (c=o ∨ c=e) ∧ (∀ k, Mark (Links K) e k → Pass K e U c k M N) ∧
      ∀ x y z, K x y z ↔ ∃ a b, M x a ∧ N y b ∧ K a b z := by
  obtain ⟨_,hit⟩ := redo_hit r v live
  exact fixed_prefixes r run hit

theorem finite_exchange (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (run : AxisRun (Links (Entries F)) e U) :
    let K := Entries F
    (∀ x y z, (∀ k, Mark (Links K) e k → PrefixRedo K e U k x y z) ↔ Redo K e U x y z) ↔
      Regular K e U := by
  intro K
  apply Iff.trans _ (redo_iff F r run)
  exact ⟨fun h x y z => (all_prefixes r run).trans (h x y z),
    fun g x y z => (all_prefixes r run).symm.trans (g x y z)⟩

theorem no_new_entries (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (two : TwoRows F e o) (read : RankTest.Readout F e o U)
    (v : Redo (Entries F) e U x y z) : F x y=z :=
  redo_sound r (fun _ _ => input_unique F r (two_cover F r two) (.inr read)) v

/- With the two reports, it suffices to retain one specified zero
   among the products of persistent assignments. -/
theorem one_zero_iff (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (two : TwoRows F e o) (read : RankTest.Readout F e o U) (et : F e t=o) :
    Redo (Entries F) e U e t o ↔ Agree (Entries F) (Redo (Entries F) e U) := by
  have run := (trace_iff r.source.diagonal.tests).mp ((readout_iff F r).mp read)
  constructor
  · intro v
    obtain ⟨_,hit⟩ := redo_hit r v (.inl r.spine.unit)
    exact fun _ _ _ => ⟨redo_cover r run hit,no_new_entries F r two read⟩
  exact fun g => (g e t o).mp et

#print axioms PrefixRedo
#print axioms finite_redo
#print axioms all_prefixes
#print axioms fixed_prefixes
#print axioms one_to_all
#print axioms finite_exchange
#print axioms no_new_entries
#print axioms one_zero_iff
end ExtensionTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
