import ReturnTurnLaw
import ReturnReflexDegree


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


variable {L : X → X → X → Prop}
variable {s n g : X}


variable {A B : X → X → X → X → Prop} {r q : X}

variable {U V G H : X → X → Prop}

/-- Neither table, a response nor a power law is supplied as data. -/
theorem tn_choice (h : tn_input Q e o) :
    (∃ A, rf_exact Q A) ∧ (∃ K L, rf_observe Q e K L) ∧
    (∀ K L, rf_observe Q e K L ↔ Agree K (Dual Q e true) ∧ Agree L (Dual Q e false)) ∧
    (∀ K L, rf_observe Q e K L → ∀ x y,
      AxisValue Q e (K x y) ∧ AxisValue Q e (L x y)) ∧
    (∀ A, rf_exact Q A → ∀ x y, Q x y ↔ rf_silent_image Q (A x y)) := by
  have g := tn_derive h
  exact ⟨rf_exists g,⟨_,_,(rf_seen g).mpr ⟨fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩⟩,
    fun _ _ => rf_seen g,fun _ _ => rf_labels g,fun _ r _ _ => rf_edges g r⟩

/-- At the unit, both exponents can be tested independently, with the
    opposite point supplied by the recovered addition. -/
theorem tn_degree (h : tn_input Q e o) (obs : rf_observe Q e K L) :
    ∃ a t d z, IntrinsicSum Q e a o ∧ Projective.form Q e true e e t ∧
      K e e d ∧ L a e z ∧ Projective.times Q e d z e ∧ ∀ m n : Nat,
      (Projective.power Q e t m d ∧
        ∃ u, Projective.power Q e t n u ∧ Projective.times Q e u z e) ↔ (m=3 ∧ n=3) := by
  have g := tn_derive h
  obtain ⟨_,st⟩ := ev_forward g
  obtain ⟨a,neg⟩ := gap_displace st.1.spine o e
  have ne : e≠o := fun eq => sc_live g.1.1 g.1.2.2.2.1 (eq.symm ▸ g.1.2.2.1)
  obtain ⟨t,d,z,r⟩ := rf_degree g obs ne neg
  exact ⟨a,t,d,z,neg,r⟩

/-- All axial square roots characterize the extra simultaneous test. -/
theorem tn_extra (h : tn_input Q e o) :
    ∃ f, Start Q e f o ∧
      (tn_law Q e o ↔ ∀ a, Radial Q e a → ∃ b, Times Q e f b b a) := by
  have g := tn_derive h
  obtain ⟨f,st⟩ := ev_forward g
  have p := st.1.spine
  have test := ev_square_iff p (ev_commute p g.2.2.2)
  obtain ⟨b,cal⟩ := g.2.2.2
  exact ⟨f,st,fun a => test.mp (rf_forward (tn_law_iff.mp a)).2,
    fun all => ⟨h.1,b,rf_any g (test.mpr all) cal⟩⟩

/-- Both kernels and the two degree tests can succeed in a growing model
    with a uniform unit and thermal response while the stronger law fails. -/
theorem tn_boundary :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o : X),
      tn_input (Links K) e o ∧ rf_observe (Links K) e K L ∧ Expands K K ∧
      (∀ u, dg_uniform K u ↔ u=e) ∧ (∀ y, ∃ w, Temperature.Response K e f y 3 2 w) ∧
      ¬ tn_law (Links K) e o := by
  obtain ⟨X,K,L,e,f,o,_,g,r,ex,un,heat,_,_,bad⟩ := rf_real_closed
  exact ⟨X,K,L,e,f,o,tn_input_iff.mpr g,r,ex,un,heat,fun law => bad (tn_law_iff.mp law)⟩

#print axioms tn_choice
#print axioms tn_degree
#print axioms tn_extra
#print axioms tn_boundary
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
