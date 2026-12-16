import ReturnBase
import ReturnSwap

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

namespace SymReturn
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

theorem origin_iff (r : ReturnsAt K e f o)
    (g : Bridge (Links K) (Links K) D) (d : D x y) : x=o ↔ y=o :=
  ⟨fun h => r.spine.pin ((g.origin d).mp (h.symm ▸ r.spine.origin)),
   fun h => r.spine.pin ((g.origin d).mpr (h.symm ▸ r.spine.origin))⟩

theorem transport_forward (r : ReturnsAt (Entries F) e f o)
    (cp : Copies F e o t) (read : RankTest.Readout F e o U)
    (g : Transport (Entries F) D) : Transport (Redo (Entries F) e U) D := by
  refine ⟨g.1,g.2.1,?_⟩
  intro x y u v a b z
  have ax := origin_iff r (Transport.links g) a
  have by' := origin_iff r (Transport.links g) b
  exact ⟨pass_cell r cp read ax.mp by'.mp id (g.2.2 a b z).mp,
    pass_cell r cp read ax.mpr by'.mpr id (g.2.2 a b z).mpr⟩

theorem graph_forward (r : ReturnsAt (Entries F) e f o)
    (cp : Copies F e o t) (read : RankTest.Readout F e o U)
    (g : Corresponds D (Entries F) (Entries F)) :
    Corresponds D (Redo (Entries F) e U) (Redo (Entries F) e U) := by
  have b := ((graph_iff r).mp g).1
  have eo {x y : X} (m : D x y) : x=e ↔ y=e := by
    obtain ⟨v,ov⟩ := g.1.1 o
    have vo := (origin_iff r b ov).mp rfl
    subst v
    have f : F o o=e := r.1.1 o
    exact ⟨fun h => ((g.2 ov ov m).mp (f.trans h.symm)).symm.trans f,
      fun h => ((g.2 ov ov m).mpr (f.trans h.symm)).symm.trans f⟩
  refine ⟨g.1,?_⟩
  intro x y z u v w dx dy dz
  have a := origin_iff r b dx
  have c := origin_iff r b dy
  exact ⟨pass_cell r cp read a.mp c.mp (eo dz).mp (g.2 dx dy dz).mp,
    pass_cell r cp read a.mpr c.mpr (eo dz).mpr (g.2 dx dy dz).mpr⟩

/- A lost centre makes even unrelated permutations into symmetries.
   Here the relation can be the graph of a genuine bijection. -/
theorem marked_equiv (rig : RigidMap D) (fixed : D a a) (d : D x y) :
    x=a ↔ y=a :=
  ⟨fun h => rig.1 (h ▸ d) fixed,fun h => rig.2 (h ▸ d) fixed⟩

theorem tiny_symmetry (small : ∀ x y z, K x y z → x=o ∧ y=o ∧ z=e)
    (cov : Covers D) (rig : RigidMap D) (doo : D o o) (dee : D e e) :
    Transport K D ∧ Corresponds D K K := by
  have pass {x y z u v w : X} (a : x=o ↔ u=o) (b : y=o ↔ v=o) (c : z=e ↔ w=e) :
      K x y z ↔ K u v w := by
    constructor
    · intro k
      obtain ⟨h,i,j⟩ := small x y z k
      rw [a.mp h,b.mp i,c.mp j]
      rw [h,i,j] at k
      exact k
    intro k
    obtain ⟨h,i,j⟩ := small u v w k
    rw [a.mpr h,b.mpr i,c.mpr j]
    rw [h,i,j] at k
    exact k
  exact ⟨⟨cov.1,cov.2,fun u v _ => pass (marked_equiv rig doo u)
        (marked_equiv rig doo v) Iff.rfl⟩,
    ⟨cov,fun u v w => pass (marked_equiv rig doo u) (marked_equiv rig doo v)
      (marked_equiv rig dee w)⟩⟩

/- Both kinds of symmetry fail for the same involution.
   On the original table, fixing e and preserving labels would already
   be a graph correspondence. -/
theorem forbidden_swap (r : ReturnsAt (Entries F) e f o)
    (cp : Copies F e o t) :
    let K := Entries F
    ∃ D, Covers D ∧ RigidMap D ∧ (∀ x y, D x y → D y x) ∧ D o o ∧ D e e ∧
      ¬ Transport K D ∧ ¬ Corresponds D K K := by
  intro K
  obtain ⟨D,cov,rig,inv,doo,dee,bad⟩ := marked_swap F r cp
  exact ⟨D,cov,rig,inv,doo,dee,
    fun g => bad ((graph_iff r).mpr ⟨Transport.links g,dee⟩),bad⟩

#print axioms origin_iff
#print axioms transport_forward
#print axioms graph_forward
#print axioms marked_equiv
#print axioms tiny_symmetry
#print axioms forbidden_swap

end SymReturn
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
