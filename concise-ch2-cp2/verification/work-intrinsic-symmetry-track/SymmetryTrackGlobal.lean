import SymmetryTrackLayer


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

/-- Ambient requirements take no transverse mark. Resolving one
    direction is constructive. Either a hit is exhibited or all
    hits in the direction are excluded. -/
def sx_env (Q : X → X → Prop) (e o : X) :=
  (∀ x y, Q x y → Q y x) ∧ Thin Q ∧ Origin Q o ∧ sx_step Q e o ∧
  (∀ x, ∃ y D, ProbeSymmetry Q D ∧ D x y ∧ Aligned Q e y) ∧
  (∀ x, (∃ t, Radial Q e t ∧ Q x t) ∨ sx_quiet Q e x)

theorem sx_env_of (st : Start Q e f o) : sx_env Q e o := by
  obtain ⟨sym,thin,z,step,turn,_⟩ := sx_site_of st
  have p := (start_iff.mp st).realizes.spine
  refine ⟨sym,thin,z,step,turn,?_⟩
  intro x
  exact (sx_reach_of st x).imp id fun al t rt hit =>
    z t (((p.vertical x).mpr al t rt).mpr hit)

theorem sx_mark (h : sx_env Q e o) : ¬ Origin Q e := by
  obtain ⟨sym,_,_,⟨_,a,_,_,_,ae,_⟩,_⟩ := h
  exact fun no => no a (sym _ _ ae)

theorem sx_aligned (h : sx_env Q e o) (one : rl_once Q e o) (na : ¬ Origin Q a)
    (ea : Aligned Q e a) (z : X) : Aligned Q e z ↔ Aligned Q a z := by
  obtain ⟨b,rb,row⟩ := ea
  have bo : b≠o := by
    rintro rfl
    exact na (fun t k => h.2.2.1 t ((row t).mpr k))
  obtain ⟨M,N,m,pin⟩ := (one b rb).resolve_left bo
  obtain ⟨t,et,tb⟩ := (pin b).mpr rfl
  have ab := (pin a).mp ⟨t,et,fun k => (tb k).trans (row k)⟩
  subst b
  have ta := (pin t).mp ⟨t,et,fun _ => Iff.rfl⟩
  subst t
  exact ⟨fun al => total_aligned_flip ((m.1.2.2 et z).mp (total_aligned_flip al)),
    fun al => total_aligned_flip ((m.1.2.2 et z).mpr (total_aligned_flip al))⟩

/-- Move an arbitrary live source to the marked direction.
    Two steps already give containment at every live source. -/
theorem sx_global (h : sx_env Q e o) (one : rl_once Q e o) (r : sx_return Q e)
    (nx : ¬ Origin Q x) (v : sx_next Q (sx_quiet Q x) z) : Aligned Q x z := by
  obtain ⟨y,ny,xy,yz⟩ := v
  obtain ⟨a,D,g,xa,ea⟩ := h.2.2.2.2.1 x
  have d := probe_bridge g
  obtain ⟨b,yb⟩ := d.left y
  obtain ⟨c,zc⟩ := d.left z
  have na := fun zero => nx ((d.origin xa).mpr zero)
  have nb := fun zero => ny ((d.origin yb).mpr zero)
  have ab := sn_move_quiet d xa yb xy
  have eb : sx_quiet Q e b := by
    intro t rt hit
    obtain ⟨u,ru,row⟩ := (sx_aligned h one na ea t).mp ⟨_,rt,fun _ => Iff.rfl⟩
    exact ab u ru (h.1 _ _ ((row b).mpr (h.1 _ _ hit)))
  have ec := sx_shorten h.1 h.2.2.1 (sx_mark h) h.2.2.2.1 r nb eb (sn_move_quiet d yb zc yz)
  exact four_aligned d.flip xa zc ((sx_aligned h one na ea c).mp ec)

#print axioms sx_env
#print axioms sx_env_of
#print axioms sx_mark
#print axioms sx_aligned
#print axioms sx_global
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
