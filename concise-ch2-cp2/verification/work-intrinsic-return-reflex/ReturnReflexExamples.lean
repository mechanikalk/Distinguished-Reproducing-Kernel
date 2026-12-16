import ReturnReflexRecord
import ReturnReflexSquare
import ReturnExposureExamples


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

theorem rf_closed :
    ∃ (X : Type) (K L : X → X → X → Prop) (e o : X) (S : Nat → X → Prop),
      rf_law (Links K) e o ∧ rf_observe (Links K) e K L ∧
      rf_solution (Links K) e K L ∧ rf_solution (Links L) e K L ∧
      (∀ A, rf_exact (Links K) A → ∀ x y, Links K x y ↔ rf_silent_image (Links K) (A x y)) ∧
      (∀ U : X → Prop, Batch U → ∃ m, ∀ n, m ≤ n → ∀ x, U x → S n x) ∧
      (∀ n, Batch (S n) ∧ cl_larger K (S n) (S (n+1))) := by
  obtain ⟨X,K,L,e,o,S,g,_,_,k,l,u,v,cover,steps⟩ := ev_closed
  have h := (ev_full g).1
  have obs : rf_observe (Links K) e K L := (rf_seen h).mpr
    ⟨fun x y z => (u x y z).trans (ev_formula h _ _ _),
      fun x y z => (v x y z).trans (ev_dual h _ _ _)⟩
  exact ⟨X,K,L,e,o,S,rf_law_iff.mpr g,obs,rf_solution_iff.mpr k,rf_solution_iff.mpr l,
    fun _ a _ _ => rf_edges h a,cover,steps⟩

/-- The calibrated pair cannot reproduce the comparison with
    its first point negated, even with the thermal response. -/
theorem rf_real_closed :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o a : X),
      ev_input (Links K) e o ∧ rf_observe (Links K) e K L ∧ Expands K K ∧
      (∀ u, dg_uniform K u ↔ u=e) ∧ (∀ y, ∃ w, Temperature.Response K e f y 3 2 w) ∧
      Plus (Links K) e f e a o ∧
      (∀ b, (∀ z, Radial (Links K) e z → ev_link (Links K) e b z b → z=e) →
        ¬ ∃ D u v, Dilation (Links K) D ∧ D e u ∧ D b v ∧ ev_link (Links K) a b u v) ∧
      ¬ rf_law (Links K) e o := by
  obtain ⟨X,K,e,f,o,a,_,r,ex,un,heat,neg,rfl,_,_,_,bad,_⟩ := dr_real_closed
  obtain ⟨h,k,_⟩ := ev_rebuilt r
  have p := r.spine
  have ra := ((p.incidence.projective_plus p.moves _ _ _).mpr neg).2.1
  have miss : ¬ ∃ i, Times (Links K) e f i i a :=
    fun sq => bad ((dr_quarter r neg).2.2.mpr sq)
  have ab : Abelian (Links K) e f := (geometry r).2.2.1
  refine ⟨X,K,ev_partner (Links K) e,e,f,o,a,h,(rf_seen h).mpr
    ⟨fun x y z => (k x y z).trans (ev_formula h _ _ _),ev_other h⟩,
    ex,un,heat,neg,fun _ cal s => miss ((rf_square p ab cal ra).mp s),?_⟩
  intro g
  exact miss ((ev_square_iff p ab).mp (rf_forward g).2 _ ra)

/-- The degree and sign tests can pass even if a comparison
    requiring a fourth root of two cannot be reproduced. -/
theorem rf_gap_closed :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o a d : X) (r : ReturnsAt K e f o),
      ev_input (Links K) e o ∧ rf_observe (Links K) e K L ∧ Expands K K ∧
      (∃ D, ordered_products r.spine D) ∧
      (∀ i j, Temperature.Decays K e f i j ↔ j < i) ∧
      (∀ w, ¬ Temperature.Response K e f e 3 2 w) ∧
      Plus (Links K) e f e e d ∧ Times (Links K) e f a a d ∧
      (∀ b, (∀ z, Radial (Links K) e z → ev_link (Links K) e b z b → z=e) →
        ¬ ∃ D u v, Dilation (Links K) D ∧ D e u ∧ D b v ∧ ev_link (Links K) a b u v) ∧
      ¬ rf_law (Links K) e o := by
  obtain ⟨X,K,L,e,f,o,r,_,k,l,_,ex,_,_,prod,dec,_,gap,d,a,_,two,_,aa,_,_,bad⟩ := dr_fourth_closed
  have ra := (product_axes aa).1
  have miss : ¬ ∃ i, Times (Links K) e f i i a := by
    intro sq
    obtain ⟨i,j,ni,w,al⟩ := (dr_swap_iff r).mpr sq
    exact bad ⟨i,j,ni,w,j,al,fun _ => Iff.rfl⟩
  have ab : Abelian (Links K) e f := (geometry r).2.2.1
  have h := (ev_rebuilt r).1
  exact ⟨X,K,L,e,f,o,a,d,r,h,(rf_seen h).mpr ⟨k,l⟩,ex,prod,dec,gap,two,aa,
    fun _ cal s => miss ((rf_square r.spine ab cal ra).mp s),
    fun g => miss ((ev_square_iff r.spine ab).mp (rf_forward g).2 _ ra)⟩

#print axioms rf_closed
#print axioms rf_real_closed
#print axioms rf_gap_closed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
