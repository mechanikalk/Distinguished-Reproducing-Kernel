import ReturnDirectionSwapAxes
import ReturnInteriorExamples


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

/-- An aligned live direction of the exchange would provide a fourth
    root of two. Its norm is a represented square root of two, giving
    the missing response at the unit. -/
theorem dr_fourth_obstruction (r : ReturnsAt K e f o)
    (miss : ∀ w, ¬ Temperature.Response K e f e 3 2 w)
    (ee : Plus (Links K) e f e e d) (fa : Adjoint (Links K) e f a a)
    (aa : Times (Links K) e f a a d) :
    ¬ ∃ x y, ¬ Origin (Links K) x ∧ dr_swap (Links K) e f a x y ∧ Aligned (Links K) x y := by
  rintro ⟨x,y,nx,xy,ray⟩
  obtain ⟨k,kk⟩ := dr_swap_aligned_root r nx xy ray
  obtain ⟨p,_,ab,_⟩ := geometry r
  obtain ⟨c,t,kc,kt,tt⟩ := script_sign_norm_product p ab kk fa aa
  obtain ⟨w,resp⟩ := (ordered_heat_point r (p.unit_pair (.inl rfl)) ee).mpr
    ⟨t,⟨k,c,kc,kt⟩,tt⟩
  exact miss w resp

/-- The signed formulas, unique unit, growth, ordered products and
    decay threshold all hold together. The square root of two exists,
    but its exchange has no invariant live direction. -/
theorem dr_fourth_closed :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o : X) (r : ReturnsAt K e f o),
      Partners K L e f o ∧ Agree K (Dual (Links K) e true) ∧
      Agree L (Dual (Links K) e false) ∧ (∀ u, dg_uniform K u ↔ u=e) ∧
      Expands K K ∧ History.Continues K e f o ∧ ordered_grows K e ∧
      (∃ D, ordered_products r.spine D) ∧
      (∀ i j, Temperature.Decays K e f i j ↔ j < i) ∧
      (∀ x n, ∃ w, Temperature.Response K e f x (n+2) 1 w) ∧
      (∀ w, ¬ Temperature.Response K e f e 3 2 w) ∧
      ∃ d a b, Plus (Links K) e f e e d ∧ Adjoint (Links K) e f a a ∧
        Times (Links K) e f a a d ∧ ¬ Origin (Links K) a ∧
        dr_pair K (dr_swap (Links K) e f a) (dr_swap (Links K) e f b) ∧
        ¬ ∃ x y, ¬ Origin (Links K) x ∧ dr_swap (Links K) e f a x y ∧ Aligned (Links K) x y := by
  obtain ⟨X,K,L,e,f,o,r,du,ex,cont,grow,prod,_,dec,whole,miss,_⟩ := ro_gap
  obtain ⟨p,anc,_,read⟩ := geometry r
  have re : Radial (Links K) e e := .inl rfl
  obtain ⟨d,ee⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin re re
  have sd := square_sum p anc (unit_square p) (unit_square p) ee
  obtain ⟨a,fa,aa⟩ := ((ordered_expansion r).mp ⟨e,grow⟩).1 d sd
  have nd := norm_sum_live p (unit_square p) (unit_square p) p.unit ee
  have na := Temperature.live_right p aa nd
  obtain ⟨b,pair⟩ := dr_swap_pair r fa.1 na
  exact ⟨X,K,L,e,f,o,r,du,read,sd_pair_dual du,dg_uniform_iff r,ex,cont,grow,prod,
    dec,whole,miss,d,a,b,ee,fa,aa,na,pair,dr_fourth_obstruction r miss ee fa aa⟩

#print axioms dr_fourth_obstruction
#print axioms dr_fourth_closed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
