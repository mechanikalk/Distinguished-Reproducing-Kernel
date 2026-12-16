import RepeatResponse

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

theorem links_agree (a : Agree K L) : Equivalent (Links K) (Links L) :=
  fun x y => or_congr (a.edges x y) (a.edges y x)

theorem shared_along (a : Agree K L) (e : X) : Agree (Common.Shared K e) (Common.Shared L e) := by
  have q := links_agree a
  intro x y z
  exact ⟨fun v U s => (redo_along a e U x y z).mp (v U (script_along q.reverse s)),
    fun v U s => (redo_along a e U x y z).mpr (v U (script_along q s))⟩

theorem fixed_hits (r : ReturnsAt K e f o) (h : Reports K e o) :
    Agree K (Common.Shared K e) ↔ ∀ U, Script (Links K) e U → ∃ z, Intersects (Links K) e U z :=
  Common.fixed_iff r (Repeat.simultaneous r h)

theorem survives (r : ReturnsAt K e f o) (h : Reports K e o) :
    (∃ x y, Links (Common.Shared K e) x y) ↔ Agree K (Common.Shared K e) := by
  constructor
  · rintro ⟨x,y,g⟩
    have small (u v : X) (k : KernelEdges (Common.Shared K e) u v) : Agree K (Common.Shared K e) := by
      obtain ⟨z,w,_,row⟩ := k
      have t := (Repeat.simultaneous r h z e w).mp (row e)
      exact (fixed_hits r h).mpr (t.2.resolve_left
        (fun bad => r.spine.unit (bad.2.symm ▸ r.spine.origin)))
    exact g.elim (small x y) (small y x)
  intro fixed
  obtain ⟨U,s⟩ := has_script h
  obtain ⟨i,j,_,ij,_⟩ := s.1
  exact ⟨i,j,(links_agree fixed i j).mp ij⟩

/- No chosen point or motion is needed. The existence of even one
   next test requires an incidence in the common table. -/
theorem restart (r : ReturnsAt K e f o) (h : Reports K e o) :
    (∃ U, Script (Links (Common.Shared K e)) e U) ↔ Agree K (Common.Shared K e) := by
  constructor
  · rintro ⟨_,⟨i,j,_,ij,_⟩,_⟩
    exact (survives r h).mp ⟨i,j,ij⟩
  intro fixed
  obtain ⟨U,s⟩ := has_script h
  exact ⟨U,script_along (links_agree fixed) s⟩

/- Write S for the common response. Every test on S(K) forces
   S(K) to agree with K. This gives an exact formula for S²(K),
   including the case where no test can run on S(K). -/
theorem second (r : ReturnsAt K e f o) (h : Reports K e o) (x y z : X) :
    Common.Shared (Common.Shared K e) e x y z ↔ (Agree K (Common.Shared K e) → K x y z) := by
  constructor
  · intro t a
    exact (a x y z).mpr ((shared_along a e x y z).mpr t)
  intro v U s
  have a := (restart r h).mp ⟨U,s⟩
  exact ((shared_along a e x y z).mp ((a x y z).mp (v a))) U s

theorem no_gain (r : ReturnsAt K e f o) (h : Reports K e o) :
    (∀ x y z, Common.Shared (Common.Shared K e) e x y z → Common.Shared K e x y z) ↔
    Agree K (Common.Shared K e) := by
  constructor
  · intro back x y z
    exact ⟨fun v => back _ _ _ ((second r h x y z).mpr (fun _ => v)),
      fun v => ((Repeat.simultaneous r h x y z).mp v).1⟩
  intro a x y z
  exact (shared_along a e x y z).mpr

theorem idempotent (r : ReturnsAt K e f o) (h : Reports K e o) :
    Agree (Common.Shared K e) (Common.Shared (Common.Shared K e) e) ↔ Agree K (Common.Shared K e) :=
  ⟨fun a => (no_gain r h).mp (fun x y z => (a x y z).mpr),fun a => shared_along a e⟩

#print axioms links_agree
#print axioms shared_along
#print axioms fixed_hits
#print axioms survives
#print axioms restart
#print axioms second
#print axioms no_gain
#print axioms idempotent

end Repeat
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
