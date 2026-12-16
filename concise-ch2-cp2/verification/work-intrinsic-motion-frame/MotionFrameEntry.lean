import MotionFrameOperators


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

/-- Recover the original incidence presentation and both tables at
    exactly the given marks. No normalization or choice of lift. -/
theorem mf_geometry (d : mf_input K e f o) :
    let Q := Links K
    let L := Dual Q e false
    Start Q e f o ∧ pr_basis Q e f o ∧ Partners K L e f o ∧
    sd_reproduce K L ∧ contact_least Q K e f o ∧ Expands K K := by
  obtain ⟨r,h⟩ := mf_exact.mp d
  have st := dual_tests_start.mp r.source.diagonal.tests
  have rep := (contact_incidence r (fun _ _ => Iff.rfl)).mpr h
  obtain ⟨least,du⟩ := sd_select_iff.mp ⟨r,h⟩
  exact ⟨st,pr_necessary st rep,partner_from_return r,du,least,
    Release.expands (datum_full r.datum) (fun _ _ _ => Iff.rfl)⟩

/-- On the returned table an observed two-step contact excludes
    scalar adjunction by the identity. The two orientations are exact. -/
theorem mf_choices (r : ReturnsAt K e f o) (m : LinkedPair K M N)
    (ez : M e z) (zt : M z t) (hit : Links K e t) :
    let Q := Links K
    (¬ ∀ u v, Adjoint Q e f u v → u=v) ∧
    ∃ k, z≠k ∧ Adjoint Q e f z k ∧ Plus Q e f z k o ∧
      ∀ x, (∃ a, pr_trial Q e x a ∧ Q e a) ↔ x=z ∨ x=k := by
  obtain ⟨k,ne,ad,other⟩ := pr_two_intermediates r (mf_trial r m ez zt) hit
  exact ⟨fun all => ne (all _ _ ad),_,ne,ad,other⟩

/-- Supply the witnesses to mf_generators, mf_quarter and mf_choices
    directly from four tests on the original table. -/
theorem mf_entry (d : mf_input K e f o) :
    ∃ r : ReturnsAt K e f o, ∃ M N z t, LinkedPair K M N ∧ M e z ∧ M z t ∧ Links K e t ∧
      CentralMotion K (fun x y => M x y ∨ N x y) ∧
      (¬ ∀ u v, Adjoint (Links K) e f u v → u=v) ∧
      ∃ i : polar_code_carrier (Links K) e, i.val z ∧ ordered_phase r.spine i ∧
        (∀ x u, (M x u ∨ N x u) → ordered_geometry_action r.spine i x u) ∧
        ordered_products r.spine (ordered_scale r.spine i) := by
  have r := (mf_exact.mp d).1
  obtain ⟨M,N,z,t,m,ez,zt,hit,_⟩ :=
    (d.1 e (pair_self K e).aligned).resolve_left (fun g => g.2 rfl)
  obtain ⟨i,iz,ph,act,prod,_⟩ := mf_generators r m ez zt hit
  exact ⟨r,M,N,z,t,m,ez,zt,hit,mf_action r m ph act,(mf_choices r m ez zt hit).1,
    i,iz,ph,act,prod⟩

theorem mf_thermal (d : mf_input K e f o) :
    joint_bound K e f o ∧ ¬ Temperature.Decays K e f 1 1 ∧
    ∀ x (N : Nat), ∃ k : Nat, N ≤ k ∧
      ∃ w, Temperature.Response K e f x (2^(k+1)+1) (2^(k+1)) w := by
  obtain ⟨r,h⟩ := mf_exact.mp d
  obtain ⟨_,_,bound,hot⟩ := joint_threshold.mp r
  exact ⟨bound,hot,((joint_pair_iff r).mp h).2⟩

/-- Read the four tests separately, at any finite depth. Include
    the rules for recovering the datum and the recording operation. -/
theorem mf_record (n : Nat) :
    let R := fold_record K n
    mf_input K e f o ↔
      R (mf_contacts K e o) ∧ R (RawOrient K e) ∧ R (LocalEdges K e f) ∧
      R (OrbitEquation K e f o) ∧ R (Start (Links K) e f o) ∧
      R (mf_input K e f o ↔ ReturnsAt K e f o ∧ script_sign_history K) ∧
      R (∀ m : Nat, ∀ P : Prop, fold_record K m P ↔ P) := by
  intro R
  constructor
  · intro d
    have r := (mf_exact.mp d).1
    have put := fold_write r n
    exact ⟨put _ d.1,put _ d.2.1,put _ d.2.2.1,put _ d.2.2.2,
      put _ (mf_geometry d).1,put _ mf_exact,(fold_rules r n).1⟩
  rintro ⟨a,b,c,g,_⟩
  exact ⟨fold_read n _ a,fold_read n _ b,fold_read n _ c,fold_read n _ g⟩

theorem mf_exists :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X),
      mf_input K e f o ∧ ¬ Repeat.Law K e f o := by
  obtain ⟨X,K,e,f,o,_,_,law,h,g⟩ := joint_exists
  exact ⟨X,K,e,f,o,mf_exact.mpr ⟨law,h⟩,g⟩

/-- A growing returned table with asymmetric comparisons can still
    fail the two-step contacts, even with all other tests present. -/
theorem mf_gap :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X),
      RawOrient K e ∧ LocalEdges K e f ∧ OrbitEquation K e f o ∧
      ReturnsAt K e f o ∧ Expands K K ∧ History.Continues K e f o ∧
      (∃ a b u v, K a b u ∧ K b a v ∧ u≠v) ∧ ¬ ordered_cycle K ∧ ¬ mf_contacts K e o := by
  obtain ⟨X,K,e,f,o,_,_,r,_,grow,cont,_,asym,fail,_,_,_,bad⟩ := pr_heat_miss
  exact ⟨X,K,e,f,o,r.rawOrient,(local_of_swap r.rawSwap).2,r.2,r,grow,cont,asym,fail,
    fun h => bad ((pr_returned r).mpr (mf_history r h))⟩

#print axioms mf_geometry
#print axioms mf_choices
#print axioms mf_entry
#print axioms mf_thermal
#print axioms mf_record
#print axioms mf_exists
#print axioms mf_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
