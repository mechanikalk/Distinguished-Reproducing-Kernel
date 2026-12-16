import ReturnKeepSeed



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
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}


/-- Preserving incidence preserves the origin and both kinds of entries. -/
theorem kp_seed_lift (p : Spine Q e f o) (d : Bridge Q Q D) :
    Transport (kp_seed Q e o) D := by
  refine ⟨d.left,d.right,?_⟩
  intro x y u v xu yv t
  have fixed : x=o ↔ u=o :=
    ⟨fun h => p.pin ((d.origin xu).mp (h.symm ▸ p.origin)),
     fun h => p.pin ((d.origin xu).mpr (h.symm ▸ p.origin))⟩
  exact or_congr (and_congr (d.edge xu yv) Iff.rfl) (and_congr fixed Iff.rfl)

theorem kp_seed_roles (p : Spine Q e f o) (r : Role (kp_seed Q e o) x y) : SameRow Q x y := by
  have one : ∀ a b u v, kp_seed Q e o a b u → kp_seed Q e o a b v → u=v := by
    rintro a b u v (⟨hit,uo⟩|⟨ao,ue⟩) (⟨hit',vo⟩|⟨ao',ve⟩)
    · exact uo.trans vo.symm
    · exact (p.origin b (ao' ▸ hit)).elim
    · exact (p.origin b (ao ▸ hit')).elim
    · exact ue.trans ve.symm
  obtain rfl := r.unique one
  exact fun _ => Iff.rfl

/-- The two input pairs (o,o) and (e,o) are silent for the same
    dilations. Only the first has the unit label in the seed. -/
theorem kp_seed_no_probes (p : Spine Q e f o) :
    ¬ PreservesProbes Q (kp_seed Q e o) := by
  intro keep
  have same := (probe_equal p (ProjectiveBalance.origin_pair p o)
    (ProjectiveBalance.pair_origin p e)).mpr rfl
  have hit := (keep o o e o same e).mp (.inr ⟨rfl,rfl⟩)
  have eq := (hit.resolve_left (fun h => p.origin e (p.symmetric h.1))).1
  exact p.unit (eq.symm ▸ p.origin)

#print axioms kp_seed_lift
#print axioms kp_seed_roles
#print axioms kp_seed_no_probes
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
