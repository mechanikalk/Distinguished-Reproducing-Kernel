import SymSurvive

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

namespace SymmetryTest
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


/- Each mark tests only a single comparison at one translated sample
   bound. Neither a paired motion nor a whole prefix is supplied. -/
def Window (F : X → X → X) (e o : X) (U : X → X → Prop) (c y : X) :=
  let P := Links (Entries F)
  ∀ j, Mark P e j → ∃ z a, Projective.plus P e c z a ∧ F a y=o ∧ MotionTest.Fits P e U z j

/- Incidence in one column determines a. Cancelling the common offset
   then determines z, so the witnesses at different marks agree. -/
theorem window_iff (F : X → X → X) (r : ReturnsAt (Entries F) e f o) :
    Window F e o U c y ↔ Observed F e o U c y := by
  have p := r.spine
  have plus := p.incidence.projective_plus p.moves
  apply Iff.trans _ (observed_iff F r).symm
  constructor
  · intro h
    obtain ⟨z,a,add,hit,_⟩ := h o (.zero p.origin)
    have ax := (plus _ _ _).mp add
    have nz : ¬ Origin (Links (Entries F)) a :=
      fun t => t y ((zero_cell F r a y).mp hit)
    obtain ⟨_,_,g,me⟩ := shift_pair r add nz
    have meet : Intersects (Links (Entries F)) e U z := by
      intro j mj
      obtain ⟨w,b,shift,contact,fit⟩ := h j mj
      have bx := (plus _ _ _).mp shift
      obtain rfl := pin_column F r bx.1 ax.1 contact hit
      exact (Seed.moves p.incidence p.moves).cancel p.origin bx ax ▸ fit
    exact ⟨a,(keep_pair g me add meet).1 _ _ me,hit⟩
  rintro ⟨a,l,hit⟩ j mj
  obtain ⟨_,z,add,meet⟩ := survives_unit r l
  exact ⟨z,a,add,hit,meet j mj⟩

theorem window_survival (F : X → X → X) (r : ReturnsAt (Entries F) e f o) :
    (∃ c y, Window F e o U c y) ↔ ∃ c a, Left (Entries F) e U c e a := by
  apply Iff.trans _ (survival_iff F r)
  exact exists_congr fun _ => exists_congr fun _ => window_iff F r

theorem window_sole (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (ra : Radial (Links (Entries F)) e a) (na : ¬ Origin (Links (Entries F)) a) :
    (∀ y, Window F e o U c y ↔ F a y=o) ↔
      ∀ b, Left (Entries F) e U c e b ↔ b=a := by
  apply Iff.trans _ (sole_iff F r ra na)
  exact ⟨fun h y => (window_iff F r).symm.trans (h y),
    fun h y => (window_iff F r).trans (h y)⟩

#print axioms Window
#print axioms window_iff
#print axioms window_survival
#print axioms window_sole
end SymmetryTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
