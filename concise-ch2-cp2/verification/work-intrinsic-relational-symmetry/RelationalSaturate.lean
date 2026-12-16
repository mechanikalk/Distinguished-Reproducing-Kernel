import RelationalSelect
import RelationalNearOrient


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

local notation "L" => Links K

theorem rl_axis_hit (g : Agree K (JointRead K e f o))
    (xy : Links K x y) : ∃ t, Links K e t := by
  have cell {a b z : X} (h : K a b z) (ab : L a b) : ∃ t, L e t := by
    obtain ⟨_,_,_,_,_,_,_,⟨t,_,pair,_⟩,_⟩ := (g _ _ _).mp h
    exact ⟨t,links_swap ((pair.2 Eq Eq e b (unit_motion K) rfl rfl).mp ab)⟩
  rcases id xy with ⟨_,_,h,_⟩|⟨_,_,h,_⟩
  · exact cell h xy
  exact cell h (links_swap xy)

/-- An observed incidence supplies a normalized return before
    substitutions have been justified at the original marks. -/
theorem rl_edge (g : Agree K (JointRead K e f o)) (part : ∀ x, ob_occurs K x)
    (rep : rl_round L e o) (ho : Origin L o) (ax : AxisOrbit K e o)
    (joint : rl_detect L e f) (near : lg_near K e) (xy : L x y) :
    ∃ i, Partner K f i ∧ ReturnsAt K e i o := by
  obtain ⟨_,ex⟩ := rl_axis_hit g xy
  obtain ⟨_,pt,et⟩ := rn_raw_probe g part ho ax.1 ex
  have rot := rn_raw_orient g part joint ho ax.1 near ex
  obtain ⟨i,pi,d⟩ := rl_select g part rep ho ax joint rot et pt
  exact ⟨i,pi,(pp_exact.mp d).1⟩

/-- The output substitution only needs to transfer existing
    incidences. Either direction supplies one, hence a local return. -/
theorem rl_saturate (g : Agree K (JointRead K e f o)) (joint : rl_detect L e f)
    (edge : ∀ x y, L x y → ∃ i, Partner K f i ∧ ReturnsAt K e i o) :
    OrbitEquation K e f o := by
  have row {a b : X} (v : Variation K e f a b) : SameRow L a b := by
    rcases v with role|⟨u,w⟩
    · intro t
      constructor
      · intro link
        obtain ⟨_,_,r⟩ := edge _ _ link
        exact (r.source.role_eq role) ▸ link
      intro link
      obtain ⟨_,_,r⟩ := edge _ _ link
      exact (r.source.role_eq role).symm ▸ link
    exact joint a b u w
  have m : Transport K (Variation K e f) :=
    ⟨fun x => ⟨x,variation_self _ _ _ _⟩,fun x => ⟨x,variation_self _ _ _ _⟩,
      fun a b => (rl_rows g).2.2 (row a) (row b)⟩
  exact fun x y z => (g x y z).trans
    (saturated_restore («L»:=JointRead K e f o) m (fun _ _ _ _ => joint_read_rows e f o) x y z).symm

/-- No incidence, no orientation or exchange, and no substitutions
    at a prior frame are taken for granted. -/
theorem rl_recover (g : Agree K (JointRead K e f o)) (part : ∀ x, ob_occurs K x)
    (rep : rl_round L e o) (joint : rl_detect L e f) (localTest : rn_pivot K e f)
    (ho : Origin L o) (live : ¬ Origin L e) :
    OrbitEquation K e f o ∧ lg_repeat K e o ∧ ∃ i, Partner K f i ∧ pp_input K e i o := by
  have ax := rl_axes g part rep ho live
  have near := rn_raw_near g part joint ho ax.1 localTest
  have edge := fun x y => rl_edge g part rep ho ax joint near (x:=x) (y:=y)
  have eq := rl_saturate g joint edge
  obtain ⟨i,pi,r⟩ := ob_supported (K:=K) (e:=e) (o:=o) (f:=f) ⟨eq,ax.1,ho,live,edge⟩ part
  have sq := (pr_arithmetic r.spine (rl_roots rep ho)).2
  have hist := (script_sign_history_iff r).mpr ((script_sign_squares_iff r).mpr sq)
  exact ⟨eq,(lg_history r).mpr hist,i,pi,pp_exact.mpr ⟨r,hist⟩⟩

#print axioms rl_axis_hit
#print axioms rl_edge
#print axioms rl_saturate
#print axioms rl_recover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
