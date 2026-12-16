import ReturnExposureLaw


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

theorem ev_comparison (h : ev_input Q e o) :
    Equivalent Q (Links (ev_kernel Q e)) ∧ WholeComparison (ev_kernel Q e) := by
  obtain ⟨⟨_,r⟩,all⟩ := ev_answers h
  obtain ⟨q,w,_,k,_⟩ := all _ r
  exact ⟨fun x y => (q x y).trans (or_congr (k.edges x y) (k.edges y x)),w.congr k⟩

/-- The raw observation has its own growth history. For this fixed
    output, extending all nonempty batches is equivalent to the
    possibility of matching individual pairs. -/
theorem ev_extension (h : ev_input Q e o) :
    ev_local Q ↔ ∀ S : X → Prop, Batch S → (∃ x, S x) →
      ∃ T, cl_larger (ev_kernel Q e) S T := by
  obtain ⟨q,w⟩ := ev_comparison h
  obtain ⟨_,_,_,r⟩ := comparison_one.mp w
  exact (ev_uniform_iff (ev_single_iff.mpr h).1 h.2.2.2).trans
    ((ev_lower h).trans ((pj_one_change q).trans
      ((pj_kernel_one r).trans ((dr_iff r).trans (cl_finite_iff r)))))

theorem ev_twice (h : ev_input Q e o) :
    Agree (sh_table (sh_table (ev_kernel Q e))) (ev_kernel Q e) := by
  obtain ⟨_,_,_,r⟩ := comparison_one.mp (ev_comparison h).2
  exact sh_reverse (sh_partner r)

/-- Vary both exponents independently. The observed pair, defined
    without a clock or powers, allows only the two cubic exponents. -/
theorem ev_degree (h : ev_input Q e o) :
    ∃ x a t d z, UnitInterior Q x ∧ UnitInterior Q a ∧ x≠o ∧
      IntrinsicSum Q x a o ∧ Projective.form Q e true x x t ∧
      ev_kernel Q e x x d ∧ sh_table (ev_kernel Q e) a x z ∧ Projective.times Q e d z e ∧
      ∀ m n : Nat, (Projective.power Q e t m d ∧
        ∃ u, Projective.power Q e t n u ∧ Projective.times Q e u z e) ↔
        (m=3 ∧ n=3) := by
  obtain ⟨g,b⟩ := ev_upper.mp h
  obtain ⟨⟨K,r⟩,all⟩ := ev_answers h
  obtain ⟨_,_,_,k,_⟩ := all K r
  obtain ⟨x,a,t,d,z,ix,ia,nx,sum,form,pos,neg,mul,test⟩ := pj_degree g b r
  exact ⟨x,a,t,d,z,ix,ia,nx,sum,form,(k _ _ _).mp pos,(sh_congr k _ _ _).mp neg,mul,test⟩

#print axioms ev_comparison
#print axioms ev_extension
#print axioms ev_twice
#print axioms ev_degree
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
