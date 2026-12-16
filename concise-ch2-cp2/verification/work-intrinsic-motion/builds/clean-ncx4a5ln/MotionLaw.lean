import MotionMaximal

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
variable {B : X → X → X} {k s : X}

namespace MotionTest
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


/- Recompute both sides of each comparison-preserving motion from
   finite probes. A single trace suffices for the return to the fixed
   origin once its freely shifted charts cover the motions. -/
def Rebase (K : X → X → X → Prop) (e o : X) (U : X → X → Prop) :=
  ∀ c, Radial (Links K) e c → Returns K e U c →
    ∀ H J v, LinkedPair K H J → H e v → Links K e v →
    ∃ V, Trace (Links K) e V ∧
      (Included K e o V (Left K e U c) (Right K e U c) ∨
       Included K e o V (Chain H (Right K e U c)) (Chain J (Left K e U c)))

def Reproduces (K : X → X → X → Prop) (e o : X) :=
  (∀ U, Trace (Links K) e U → Regular K e U) ∧
  ∃ U, Trace (Links K) e U ∧ Rebase K e o U

theorem rebase_iff (r : ReturnsAt K e f o) (run : Trace (Links K) e U) (reg : Regular K e U) :
    Rebase K e o U ↔ RangeLaw K e o := by
  constructor
  · intro base M N g H J v h hv ev
    obtain ⟨c,rc,ret,⟨l,b⟩,_⟩ := atlas r ((trace_iff r.source.diagonal.tests).mp run) reg g
    obtain ⟨V,tr,t⟩ := base c rc ret H J v h hv ev
    refine ⟨V,tr,?_⟩
    rcases t with ⟨i,j⟩|⟨i,j⟩
    · exact .inl ⟨fun x y a => i x y (l x y a),fun x y a => j x y (b x y a)⟩
    apply Or.inr
    constructor
    · rintro x y ⟨z,xz,zy⟩
      exact i x y ⟨z,xz,b z y zy⟩
    rintro x y ⟨z,xz,zy⟩
    exact j x y ⟨z,xz,l z y zy⟩
  exact fun law _ _ g => law _ _ g

theorem full_range (r : ReturnsAt K e f o) (s : Reproduces K e o) :
    RangeLaw K e o ∧ ∀ U, Trace (Links K) e U → Rebase K e o U := by
  obtain ⟨all,V,tr,b⟩ := s
  have law := (rebase_iff r tr (all V tr)).mp b
  exact ⟨law,fun U run => (rebase_iff r run (all U run)).mpr law⟩

theorem reproduction_iff (r : ReturnsAt K e f o) :
    Reproduces K e o ↔ ReflectionTest.Balance (Links K) e := by
  have d := r.source.diagonal.tests
  constructor
  · intro s
    have visible := (range_iff r).mp (full_range r s).1
    refine ⟨?_,(orbit_iff r).mp visible⟩
    intro U run
    have paired := (axis_run d).mp run
    have reg := s.1 U ((trace_iff d).mpr run)
    obtain ⟨z,hit,only⟩ := (regular_iff r run).mp reg
    obtain ⟨y,track,yz⟩ := Marks.has_track d paired hit
    refine ⟨y,track,?_⟩
    intro x tx
    obtain ⟨rx,w,_,xw,hw⟩ := (Marks.tracks_iff d).mp tx
    obtain rfl := only w hw
    exact Marks.unique d (Escape.run_radial d paired hit) rx track.1
      (Marks.reverse d xw) (Marks.reverse d yz)
  intro b
  have m := (ReflectionTest.balance_iff d).mp b
  have all (U) (t : Trace (Links K) e U) : Regular K e U := by
    have run := (trace_iff d).mp t
    obtain ⟨z,_,hit,only,_⟩ := Marks.common d m ((axis_run d).mp run)
    exact (regular_iff r run).mpr ⟨z,hit,only⟩
  have visible := (orbit_iff r).mpr b.2
  obtain ⟨U,y,run,_⟩ := visible.1
  have tr := (trace_iff d).mpr run
  exact ⟨all,U,tr,(rebase_iff r tr (all U tr)).mpr ((range_iff r).mpr visible)⟩

#print axioms Rebase
#print axioms Reproduces
#print axioms rebase_iff
#print axioms full_range
#print axioms reproduction_iff
end MotionTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
