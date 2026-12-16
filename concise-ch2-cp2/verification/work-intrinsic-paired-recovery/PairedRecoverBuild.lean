import PairedRecoverTrial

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

open NativeIncidencePlane (Same)

/-- The initial frame only identifies a working pencil and a transverse
    direction. The working mark is allowed to have arbitrary length. -/
def pr_basis (Q : X → X → Prop) (e f o : X) :=
  Origin Q o ∧ (∀ {a x}, Radial Q e a → Q a x → Q x a) ∧
  DistinctAxis Q e ∧ Detects Q e f ∧ ExchangeAxes Q e f ∧ Homogeneous Q e ∧
  (∃ M, Generation.Slide Q f M ∧ M o e) ∧ (∀ x, ∃ a, Radial Q e a ∧ Same Q e a x) ∧
  pr_repeat Q e ∧ ∃ z a, pr_trial Q e z a ∧ Q e a ∧ ¬ Q z z

theorem pr_frame (d : pr_basis Q e f o) :
    WeakSketch Q e f o ∧ Commute Q ∧ contact_repeat Q ∧
    ∃ b c, Radial Q e b ∧ Start Q b c o ∧ sd_probe_repeat Q b := by
  obtain ⟨ho,rev,axis,det,swap,hom,step,col,test,z,a,t,hit,free⟩ := d
  have sk := pr_sketch ⟨_,_,hit⟩ test ho rev axis det swap hom step col
  obtain ⟨rz,_,c,st,sd⟩ := pr_trial_normal sk.spine test t hit free
  exact ⟨sk,pr_commute sk.spine test,pr_local sk.spine test,_,_,rz,st,sd⟩

theorem pr_necessary (st : Start Q e f o) (rep : contact_repeat Q) :
    pr_basis Q e f o := by
  obtain ⟨r,eq⟩ := tests_return (dual_tests_start.mpr st)
  have s := st.1
  obtain ⟨a,c⟩ := (commute_presents s.spine).mp (start_iff.mp st)
  have irr := prc_free s.spine a ((commute_abelian s.spine).mp c)
  have test := pr_unmarked_test r eq ((contact_incidence r eq).mp rep) s.unit
  exact ⟨s.origin,s.reverse,s.axis,s.detect,s.exchange,s.orbits,s.slide,s.read,test,
    (pr_trial_iff s.spine test).mpr ⟨prc_edge s.spine a,fun x _ => irr x⟩⟩

/-- No chosen contact unit, scalar operation, involution, exponent,
    operator or temperature parameter occurs in the input. -/
theorem pr_build (d : pr_basis Q e f o) :
    ∃ b c, let K := Dual Q b true
      let L := Dual Q b false
      Radial Q e b ∧ Start Q b c o ∧ Partners K L b c o ∧ Equivalent Q (Links K) ∧
      ReturnsAt K b c o ∧ script_sign_history K ∧ sd_reproduce K L ∧
      contact_least Q K b c o ∧ (∀ A, contact_least Q A b c o → Agree A K) ∧
      (∀ x, ¬ Origin Q x → pr_repeat Q x) ∧ (∀ x, ¬ Q x x) := by
  obtain ⟨_,_,_,b,c,rb,st,repeatable⟩ := pr_frame d
  obtain ⟨du,eq,r,h,t,l,one⟩ := sd_raw_build st repeatable
  have p := st.1.spine
  obtain ⟨a,m⟩ := (commute_presents p).mp (start_iff.mp st)
  exact ⟨b,c,rb,st,du,eq,r,h,t,l,one,fun _ => pr_unmarked_test r eq h,
    prc_free p a ((commute_abelian p).mp m)⟩

theorem pr_iff :
    (∃ e f o, pr_basis Q e f o) ↔
    ∃ K e f o, ReturnsAt K e f o ∧ Equivalent Q (Links K) ∧ script_sign_history K := by
  constructor
  · rintro ⟨_,_,_,d⟩
    obtain ⟨_,_,_,_,_,eq,r,h,_⟩ := pr_build d
    exact ⟨_,_,_,_,r,eq,h⟩
  rintro ⟨K,e,f,o,r,eq,h⟩
  have test := (contact_incidence r eq).mpr h
  have st := dual_tests_start.mp r.source.diagonal.tests
  exact ⟨e,f,o,pr_necessary (start_equiv st eq.reverse) test⟩

#print axioms pr_basis
#print axioms pr_frame
#print axioms pr_necessary
#print axioms pr_build
#print axioms pr_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
