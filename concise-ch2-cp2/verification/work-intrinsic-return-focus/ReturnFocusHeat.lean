import ReturnFocusPath
import ReturnFocusLoop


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

theorem fc_units (r : ReturnsAt K e f o) (d : sc_pair (Links K) D D)
    (m : sc_pair (Links K) M M) : rs_edge (Links K) D D M := by
  obtain ⟨_,a,_,_,ae,_⟩ := sc_shift_of (dual_tests_start.mp (links_tests r.datum))
  obtain ⟨u,au⟩ := d.1.1 a
  obtain ⟨v,av⟩ := m.1.1 a
  obtain ⟨z,uz⟩ := m.1.1 u
  obtain ⟨k,vk⟩ := d.1.1 v
  obtain ⟨t,et⟩ := m.1.1 e
  obtain ⟨w,tw⟩ := d.1.1 t
  have row := ((mi_central r).mp d).2 M ((mi_central r).mp m).1 au av uz vk
  exact ⟨a,e,z,w,ae,⟨u,au,uz⟩,⟨t,et,tw⟩,(row w).mpr
    ((d.2.2 vk tw).mp ((m.2.2 av et).mp ae))⟩

theorem fc_path_heat (r : ReturnsAt K e f o)
    (heat : ∀ x, ∃ w, Temperature.Response K e f x 3 2 w) (ra : Radial (Links K) e a) :
    a=o ∨ ∃ b D, fc_path (Links K) e a b D := by
  rcases rl_one_hit (rl_once_of r) ra with eq|⟨⟨M,N,m,ea⟩,_⟩
  · exact .inl eq
  obtain ⟨U,V,D,z,b,u,d,ez,bz,ba⟩ := ex_make r heat (sc_basic m) ea
  exact .inr ⟨b,D,U,V,z,u,d,ez,bz,ba⟩

/-- On a returning chart the target condition is exactly thermal.
    The double comparison is logically separate. -/
theorem fc_heat (r : ReturnsAt K e f o) :
    fc_targets (Links K) e o ↔ ∀ x, ∃ w, Temperature.Response K e f x 3 2 w := by
  constructor
  · exact fun h => ex_heat r (ex_local ((ex_global_one r).mp (fc_sample r.spine h)))
  intro heat a h ra rh
  rcases fc_path_heat r heat ra with eq|⟨b,D,U,V,z,u,d,ez,bz,ba⟩
  · exact .inl eq
  rcases fc_path_heat r heat rh with eq|⟨k,C,P,T,t,p,q,et,kt,kh⟩
  · exact .inr (.inl eq)
  exact .inr (.inr ⟨b,k,D,C,⟨U,V,z,u,d,ez,bz,ba⟩,⟨P,T,t,p,q,et,kt,kh⟩,
    fun _ _ => fc_units r d q⟩)

theorem fc_round (st : Start Q e f o) (h : fc_targets Q e o) (l : fc_loop Q) :
    rl_round Q e o := by
  obtain ⟨r,s,_⟩ := sx_dual st
  have b := ex_equiv s
  have samp := ex_one_sample b (fc_sample (start_iff.mp st).realizes.spine h)
  have heat := ex_heat r (ex_local ((ex_global_one r).mp samp))
  have two := (rs_balance r).mpr ⟨heat,(fc_loop_iff r).mp (fc_loop_map b l)⟩
  have c := (rs_marked.mp ((rs_two_iff (dual_tests_start.mp (links_tests r.datum))).mp two)).2
  exact (bn_move_round s e o).mpr ((sc_marked (dual_tests_start.mp (links_tests r.datum))).mp c)

#print axioms fc_units
#print axioms fc_path_heat
#print axioms fc_heat
#print axioms fc_round
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
