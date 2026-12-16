import RepeatNext
import RepeatSymmetry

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

namespace Repeat
open EdgeTest hiding Reports
open Driven
open ActionFrame (Active Focus Branches finite_branches single active_frame local_return of_function again twin_step)
open SymReturn
open ExtensionTest
open OrbitTest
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

variable {F : X → X → X}

open Common (Restrict)

theorem second_iff (r : ReturnsAt K e f o) (h : Reports K e o) :
    Agree K (Common.Shared (Common.Shared K e) e) ↔ ¬ ¬ Agree K (Common.Shared K e) := by
  constructor
  · intro a no
    have v := (a o o o).mpr ((second r h o o o).mpr (fun b => (no b).elim))
    exact r.spine.unit ((single r v (r.1.1 o)) ▸ r.spine.origin)
  intro nn x y z
  refine ⟨fun v => (second r h x y z).mpr (fun _ => v),?_⟩
  intro t
  exact Common.stable_value r (fun no => nn (fun a => no ((second r h x y z).mp t a)))

/- Equality of all symmetries sees exactly the second return. -/
theorem symmetry_iff (r : ReturnsAt K e f o) (h : Reports K e o) :
    (∀ D, Corresponds D (Common.Shared K e) (Common.Shared K e) ↔ Corresponds D K K) ↔ Agree K (Common.Shared (Common.Shared K e) e) := by
  apply (shared_symmetries r h).trans
  apply Iff.trans _ (second_iff r h).symm
  exact not_congr (not_congr (fixed_hits r h).symm)

theorem script_not_full (s : Script (Links K) e U) (all : ∀ x y z, K x y z) : False := by
  obtain ⟨u,zero,_⟩ := script_seed s
  exact zero u (.inl ⟨u,u,all _ _ _,fun _ => all _ _ _⟩)

theorem test_second (r : ReturnsAt K e f o) (h : Reports K e o)
    (s : Script (Links (Common.Shared (Common.Shared K e) e)) e U) : Agree K (Common.Shared (Common.Shared K e) e) := by
  apply (second_iff r h).mpr
  intro n
  exact script_not_full s (fun x y z => (second r h x y z).mpr fun a => (n a).elim)

/- A formula for the third return. Under double negation of the
   first fixed point, the second table is K and the third is S(K). -/
theorem third (r : ReturnsAt K e f o) (h : Reports K e o) (x y z : X) :
    (Common.Shared (Common.Shared (Common.Shared K e) e) e) x y z ↔ (¬ ¬ Agree K (Common.Shared K e) → (Common.Shared K e) x y z) := by
  constructor
  · intro v nn
    exact (shared_along ((second_iff r h).mpr nn) e x y z).mpr v
  intro step U s
  have a := test_second r h s
  exact ((shared_along a e x y z).mp (step ((second_iff r h).mp a))) U s

theorem stability_iff (r : ReturnsAt K e f o) (h : Reports K e o) :
    Agree (Common.Shared (Common.Shared K e) e) (Common.Shared (Common.Shared (Common.Shared K e) e) e) ↔ (¬ ¬ Agree K (Common.Shared K e) → Agree K (Common.Shared K e)) := by
  constructor
  · intro g nn
    have a := (second_iff r h).mpr nn
    intro x y z
    exact ((a x y z).trans (g x y z)).trans (shared_along a e x y z).symm
  intro st x y z
  apply (second r h x y z).trans
  apply Iff.trans _ (third r h x y z).symm
  exact ⟨fun b nn => (st nn x y z).mp (b (st nn)),
    fun v g => (g x y z).mpr (v (fun n => n g))⟩

/- From the second return onward there are at most two tables up
   to comparison agreement. No excluded middle on persistence. -/
theorem fourth (r : ReturnsAt K e f o) (h : Reports K e o) :
    Agree (Common.Shared (Common.Shared K e) e) (Common.Shared (Common.Shared (Common.Shared (Common.Shared K e) e) e) e) := by
  intro x y z
  constructor
  · intro w U s
    have nn : ¬ ¬ Agree K (Common.Shared K e) := by
      intro n
      exact script_not_full s (fun i j k => (third r h i j k).mpr fun u => (u n).elim)
    have b := shared_along ((second_iff r h).mpr nn) e
    exact ((shared_along b e x y z).mp w) U s
  intro v
  apply (second r h x y z).mpr
  intro g
  have a := (second_iff r h).mpr (fun n => n g)
  exact (a x y z).mpr ((shared_along (shared_along a e) e x y z).mpr v)

theorem joint_iff (r : ReturnsAt K e f o) (h : Reports K e o) :
    Agree K (Common.Shared K e) ↔
      (∀ D, Corresponds D (Common.Shared K e) (Common.Shared K e) ↔ Corresponds D K K) ∧ Agree (Common.Shared (Common.Shared K e) e) (Common.Shared (Common.Shared (Common.Shared K e) e) e) := by
  have sym := (symmetry_iff r h).trans (second_iff r h)
  exact ⟨fun a => ⟨sym.mpr (fun n => n a),(stability_iff r h).mpr (fun _ => a)⟩,
    fun w => (stability_iff r h).mp w.2 (sym.mp w.1)⟩

#print axioms second_iff
#print axioms symmetry_iff
#print axioms script_not_full
#print axioms test_second
#print axioms third
#print axioms stability_iff
#print axioms fourth
#print axioms joint_iff

end Repeat
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
