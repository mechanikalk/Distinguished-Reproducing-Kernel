import SignedDiagEntry

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power)

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

/-- A history supplies two exact steps on the original carrier even if
    alignment is witnessed by a different name for the endpoint row. -/
theorem prb_aligned (r : ReturnsAt K e f o) (eq : Equivalent Q (Links K))
    (h : script_sign_history K) (nx : ¬ Origin Q x) (al : Aligned Q x a)
    (na : ¬ Origin Q a) :
    ∃ M N z, LineMotion Q M ∧ LineMotion Q N ∧
      (∀ {x y u v}, M x u → N y v → SameProbes Q x y u v) ∧ M x z ∧ M z a := by
  have live : ¬ Origin (Links K) x := fun g => nx ((eq.origin _).mpr g)
  rcases (total_orbit r.datum live).mp ((aligned_change eq _ _).mp al) with rfl|pa
  · exact (na ((eq.origin _).mpr r.spine.origin)).elim
  obtain ⟨M,N,z,m,xz,za⟩ :=
    (script_sign_one_iff r live).mp ((script_sign_history_iff r).mp h) a pa
  exact ⟨M,N,z,power_line_along eq.reverse m.1,power_line_along eq.reverse m.2.1,
    fun xu yv => probes_under eq.reverse (r.source.paired_probes m xu yv),xz,za⟩

/-- The origin and the choice of radial axis need no explicit labels. -/
theorem prb_all (r : ReturnsAt K e f o) (eq : Equivalent Q (Links K))
    (h : script_sign_history K) :
    ∀ x a, ¬ Origin Q x → Radial Q x a → ¬ Origin Q a →
      ∃ M N z, LineMotion Q M ∧ LineMotion Q N ∧
        (∀ {x y u v}, M x u → N y v → SameProbes Q x y u v) ∧ M x z ∧ M z a := by
  intro x a nx ra na
  exact prb_aligned r eq h nx ⟨_,ra,fun _ => Iff.rfl⟩ na

theorem prb_back (r : ReturnsAt K e f o) (eq : Equivalent Q (Links K))
    (h : script_sign_history K) :
    ∀ a, Radial Q e a → ¬ Origin Q a →
      ∃ M N z, LineMotion Q M ∧ LineMotion Q N ∧
        (∀ {x y u v}, M x u → N y v → SameProbes Q x y u v) ∧ M e z ∧ M z a :=
  fun a => prb_all r eq h e a (fun g => r.spine.unit ((eq.origin _).mp g))

#print axioms prb_aligned
#print axioms prb_all
#print axioms prb_back
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
