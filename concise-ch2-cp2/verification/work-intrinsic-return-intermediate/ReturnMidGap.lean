import ReturnMidInvariants
import ReturnMidBinary
import ReturnMidMissing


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

/-- A third inequivalent symmetric assignment has neither contact.
    Even with both ordered product laws, all symmetric assignments
    share the indicated motions, sums and growth, while the third
    cannot itself support a starting chart at any marks. -/
theorem mi_gap :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o : X) (r : ReturnsAt K e f o),
      let Q := Links K
      Partners K L e f o ∧ Expands K K ∧ History.Continues K e f o ∧
      (∃ d, ordered_products r.spine d) ∧
      (∀ i j, Temperature.Decays K e f i j ↔ j < i) ∧
      (∀ w, ¬ Temperature.Response K e f e 3 2 w) ∧
      Start Q e f o ∧ mi_grow Q e ∧ ¬ mi_two Q ∧ ¬ cl_datum K ∧ ¬ sc_datum Q ∧
      (∀ M, sc_pair Q M (Reverse M) →
        (∀ x y, ProbeHit Q M x y → ProbeHit Q M y x) ∧
        (∀ U V, sc_pair (ProbeHit Q M) U V ↔ sc_pair Q U V) ∧
        (∀ D, sc_turn (ProbeHit Q M) D ↔ sc_turn Q D) ∧
        (∀ x y z, IntrinsicSum (ProbeHit Q M) x y z ↔ IntrinsicSum Q x y z) ∧
        ∀ x, mi_grow (ProbeHit Q M) x ↔ mi_grow Q x) ∧
      ∃ M S t d, sc_pair Q Eq (Reverse Eq) ∧ sc_pair Q M (Reverse M) ∧
        sc_pair Q S (Reverse S) ∧ K e e d ∧ M e t ∧ M t d ∧
        ¬ mi_same Q Eq M ∧ ¬ mi_same Q M S ∧ ¬ mi_same Q S Eq ∧
        (¬ ∃ z, ProbeHit Q M z z) ∧ ¬ mi_antipodal (ProbeHit Q M) ∧
        ¬ ∃ a b c, Start (ProbeHit Q M) a b c := by
  obtain ⟨X,K,L,e,f,o,r,du,ex,cont,grow,prod,_,dec,_,miss,_⟩ := ro_gap
  obtain ⟨d,cell⟩ := Escape.table_value r e e
  obtain ⟨M,t,m,et,td,noDiag,noOpp⟩ := mi_missing du grow cell miss
  obtain ⟨S,_,s,_,_,loop,_,diff⟩ := mi_minus du
  have st := dual_tests_start.mp (links_tests r.datum)
  have noTwo : ¬ mi_two (Links K) := fun two =>
    (mi_observe du two M m).elim noDiag noOpp
  refine ⟨X,K,L,e,f,o,r,du,ex,cont,prod,dec,miss,st,(mi_grow_iff r).mpr grow,noTwo,
    fun h => noTwo (mi_exact.mp h).2.2,fun h => noTwo (mi_datum.mp h).2.2,
    fun _ h => ⟨(mi_symmetry (sx_env_of st).1 h).mp h,mi_shared st h⟩,
    M,S,t,d,mi_id _,m,s,cell,et,td,?_,?_,fun g => diff (mi_flip g),noDiag,noOpp,?_⟩
  · rintro ⟨_,u⟩
    exact noOpp (mi_antipodal_map u (mi_plus du).1)
  · rintro ⟨_,v⟩
    exact noDiag (mi_diagonal_map v.flip loop)
  rintro ⟨a,b,c,chart⟩
  obtain ⟨r',eq,_⟩ := sx_dual chart
  have b' : Bridge (ProbeHit (Links (Dual (ProbeHit (Links K) M) a true)) Eq)
      (ProbeHit (Links K) M) Eq := by
    refine ⟨fun x => ⟨x,rfl⟩,fun x => ⟨x,rfl⟩,?_⟩
    rintro _ _ _ _ rfl rfl
    exact (identity_probe _ _).trans (eq _ _).symm
  exact noOpp (mi_antipodal_map b' (mi_plus (nx_partner r')).1)

#print axioms mi_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

