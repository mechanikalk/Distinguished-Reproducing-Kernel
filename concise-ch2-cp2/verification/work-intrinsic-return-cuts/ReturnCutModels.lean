import ReturnCutCountable
import ReturnCutJoint
import ReturnCutSelection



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


variable {L A B : X → X → X → Prop} {s s' : Bool}

/-- The two signed kernels and their independent degrees are present
    even with no asymmetric label. Scalar conjugation here is trivial. -/
theorem kc_fixed_model :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o : X),
      kc_trial K L e f o ∧ (∀ a, dg_uniform K a ↔ a=e) ∧
      (∀ x y u v, K x y u → K y x v → u=v) ∧
      (∀ x, x≠o → ∃ h, kc_cut K e f o x h) ∧ ¬ ir_datum (Links K) := by
  obtain ⟨X,K,e,f,o,r,un,peak,stop,_,bad⟩ := fr_frozen
  refine ⟨X,K,_,e,f,o,kc_trial_iff.mpr (nx_partner r),un,?_,
    fun x nx => (kc_peak r nx).mpr (peak x nx),bad⟩
  intro x y u v xy yx
  obtain ⟨p,_,_,_⟩ := geometry r
  have adj := Cycle.flip r xy yx
  rcases axis_split p adj.radial adj.1 with eq|ne
  · exact eq
  exact (stop ((fr_progress_iff r).mpr ⟨x,y,u,v,xy,yx,ne⟩)).elim

/-- Both kernels and the normalized operators coexist with fresh
    simultaneous responses to every finite set of comparisons. Yet no
    scalar represents the greatest lower bound at the unit endpoint. -/
theorem kc_gap_model :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o : X) (r : ReturnsAt K e f o),
      kc_trial K L e f o ∧ (∀ a, dg_uniform K a ↔ a=e) ∧
      (∃ d, ordered_products r.spine d) ∧ kc_fresh K e f o ∧
      (¬ ∃ h, kc_cut K e f o e h) ∧ ¬ ir_datum (Links K) := by
  obtain ⟨X,K,L,e,f,o,r,du,un,prod,grow,miss,bad,_⟩ := fr_missing
  have live : e≠o := fun eq => r.spine.unit (eq.symm ▸ r.spine.origin)
  exact ⟨X,K,L,e,f,o,r,kc_trial_iff.mpr du,un,prod,(kc_fresh_iff r).mpr grow,
    fun h => miss ((kc_peak r live).mp h),bad⟩

/-- Even the stronger sentence, with all bounds attained and arbitrarily
    fresh simultaneous improvements, has an enumerable point model. -/
theorem kc_full_model :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o : X),
      (∃ put : Nat → X, ∀ x, ∃ n, put n=x) ∧ kc_trial K L e f o ∧
      (∀ a, dg_uniform K a ↔ a=e) ∧ ir_datum (Links K) ∧
      kc_fresh K e f o ∧ ∀ x, x≠o → ∃ h, kc_cut K e f o x h := by
  obtain ⟨X,K,L,e,f,o,num,r,du,full⟩ := kc_countable
  exact ⟨X,K,L,e,f,o,num,kc_trial_iff.mpr du,dg_uniform_iff r,full,(kc_joint r).mp full⟩

#print axioms kc_fixed_model
#print axioms kc_gap_model
#print axioms kc_full_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
