import OrbitEntry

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


/- The two arguments pass their finite tests separately. Only the offset
   is common. The surviving arguments are then compared in the original
   table, retaining the actual label. -/
def Redo (K : X → X → X → Prop) (e : X) (U : X → X → Prop) (x y z : X) :=
  ∃ c a b, Left K e U c x a ∧ Right K e U c y b ∧ K a b z

theorem redo_hit (r : ReturnsAt K e f o) (v : Redo K e U x y z)
    (live : ¬ Origin (Links K) x ∨ ¬ Origin (Links K) y) :
    ∃ t, Intersects (Links K) e U t := by
  obtain ⟨_,_,_,l,b,_⟩ := v
  rcases live with nx|ny
  · obtain ⟨t,_,_,_,_,_,_,_,h⟩ := persist_left r l nx
    exact ⟨t,h⟩
  obtain ⟨t,_,_,_,_,_,_,_,h⟩ := persist_right r b ny
  exact ⟨t,h⟩

theorem redo_cover (r : ReturnsAt K e f o) (run : AxisRun (Links K) e U)
    (hit : Intersects (Links K) e U t) (v : K x y z) : Redo K e U x y z := by
  have d := r.source.diagonal.tests
  obtain ⟨c,_,M,N,_,g,me,add⟩ := can_shift r (Escape.run_radial d ((axis_run d).mp run) hit)
  obtain ⟨a,ma⟩ := g.1.1 x
  obtain ⟨b,nb⟩ := g.2.1.1 y
  obtain ⟨left,right⟩ := keep_pair g me add hit
  exact ⟨c,a,b,left x a ma,right y b nb,(g.2.2 ma nb z).1.mp v⟩

/- Coverage at the original constant row and unit column already
   forces coverage everywhere. No separation of limits is needed. -/
theorem redo_active (r : ReturnsAt K e f o) (run : AxisRun (Links K) e U) :
    (∀ x y z, K x y z → Redo K e U x y z) ↔ ∃ t, Intersects (Links K) e U t := by
  constructor
  · intro h
    exact redo_hit r (h o e e (r.1.1 e)) (.inr r.spine.unit)
  rintro ⟨_,hit⟩ _ _ _ v
  exact redo_cover r run hit v

theorem redo_sound (r : ReturnsAt K e f o)
    (single : ∀ a b, Intersects (Links K) e U a → Intersects (Links K) e U b → a=b)
    (v : Redo K e U x y z) : K x y z := by
  obtain ⟨c,a,b,left,right,k⟩ := v
  have read (g : MotionTest.Returns K e U c) := (g.2.2 left right z).1.mpr k
  rcases nonzero_input r.spine x with zx|nx
  · rcases nonzero_input r.spine y with zy|ny
    · obtain ⟨_,_,m,l⟩ := left o (.zero r.spine.origin)
      obtain ⟨_,_,n,h⟩ := right o (.zero r.spine.origin)
      have xa := (r.spine.pin zx).trans (r.spine.pin ((m.1.zero l).mp zx)).symm
      have yb := (r.spine.pin zy).trans (r.spine.pin ((n.1.swap.zero h).mp zy)).symm
      exact xa.symm ▸ yb.symm ▸ k
    obtain ⟨_,_,_,_,g,me,_,sh,hit⟩ := persist_right r right ny
    exact read (recombine r g me sh hit (fun _ h => single _ _ h hit))
  obtain ⟨_,_,_,_,g,me,_,sh,hit⟩ := persist_left r left nx
  exact read (recombine r g me sh hit (fun _ h => single _ _ h hit))

theorem redo_of_regular (r : ReturnsAt K e f o) (run : AxisRun (Links K) e U)
    (reg : Regular K e U) : Agree K (Redo K e U) := by
  obtain ⟨_,hit,only⟩ := (regular_iff r run).mp reg
  exact fun _ _ _ => ⟨redo_cover r run hit,redo_sound r
    (fun _ _ h g => (only _ h).trans (only _ g).symm)⟩

#print axioms Redo
#print axioms redo_hit
#print axioms redo_cover
#print axioms redo_active
#print axioms redo_sound
#print axioms redo_of_regular
end ExtensionTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
