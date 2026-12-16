import ReturnExposureObstruction
import ReturnProjectivityExamples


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

theorem ev_closed :
    ∃ (X : Type) (K L : X → X → X → Prop) (e o : X) (A : Nat → X → Prop),
      ev_law (Links K) e o ∧ ev_column_test (Links K) e ∧ ev_shared (Links K) ∧
      ev_solution (Links K) e K L ∧ ev_solution (Links L) e K L ∧
      Agree K (ev_kernel (Links K) e) ∧ Agree L (sh_table (ev_kernel (Links K) e)) ∧
      (∀ S : X → Prop, Batch S → ∃ m, ∀ n, m ≤ n → ∀ x, S x → A n x) ∧
      (∀ n, Batch (A n) ∧ cl_larger K (A n) (A (n+1))) := by
  obtain ⟨X,K,L,e,o,A,g,_,_,k,l,u,v,cover,steps⟩ := pj_closed
  have law := ev_law_iff.mpr g
  obtain ⟨h,t⟩ := ev_full law
  exact ⟨X,K,L,e,o,A,law,(ev_column_iff h).mpr t,t,ev_solution_iff.mpr k,ev_solution_iff.mpr l,
    fun x y z => (u x y z).trans (ev_formula h _ _ _).symm,
    fun x y z => (v x y z).trans (ev_dual h _ _ _).symm,cover,steps⟩

/-- The failed reading occurs at 1+x=-1, for every admissible
    calibration. The same model has the one-slot response. -/
theorem ev_real_closed :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o a x : X),
      ev_input (Links K) e o ∧ ev_single (Links K) ∧ Agree K (ev_kernel (Links K) e) ∧
      Expands K K ∧ (∀ u, dg_uniform K u ↔ u=e) ∧
      (∀ y, ∃ w, Temperature.Response K e f y 3 2 w) ∧
      Plus (Links K) e f e a o ∧ Plus (Links K) e f e x a ∧
      Radial (Links K) e x ∧ ¬ Links K x e ∧
      (∀ b, (∀ z, Radial (Links K) e z → ev_link (Links K) e b z b → z=e) →
        ¬ ev_fit (Links K) (ev_relay (Links K) x e) e b) ∧ ¬ ev_local (Links K) := by
  obtain ⟨X,K,e,f,o,a,_,r,ex,un,heat,neg,rfl,_,_,_,bad,_⟩ := dr_real_closed
  have ra := ((r.spine.incidence.projective_plus r.spine.moves _ _ _).mpr neg).2.1
  obtain ⟨x,rx,t,nx,no⟩ := ev_obstruction r ra
    (fun square => bad ((dr_quarter r neg).2.2.mpr square))
  obtain ⟨h,k,_⟩ := ev_rebuilt r
  refine ⟨X,K,e,f,o,a,x,h,(ev_single_iff.mpr h).2.2,k,ex,un,heat,neg,t,rx,nx,no,?_⟩
  intro l
  obtain ⟨_,cal,col⟩ := ev_column_of h l
  exact no _ cal (col x rx nx)

/-- Ordered products and the decay threshold still permit the
    obstruction at 1+x=a with a²=2. -/
theorem ev_gap_closed :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o a d x : X) (r : ReturnsAt K e f o),
      ev_input (Links K) e o ∧ Partners K L e f o ∧ Expands K K ∧
      (∃ D, ordered_products r.spine D) ∧
      (∀ i j, Temperature.Decays K e f i j ↔ j < i) ∧
      (∀ w, ¬ Temperature.Response K e f e 3 2 w) ∧
      Plus (Links K) e f e e d ∧ Times (Links K) e f a a d ∧ Plus (Links K) e f e x a ∧
      Radial (Links K) e x ∧ ¬ Links K x e ∧
      (∀ b, (∀ z, Radial (Links K) e z → ev_link (Links K) e b z b → z=e) →
        ¬ ev_fit (Links K) (ev_relay (Links K) x e) e b) ∧ ¬ ev_shared (Links K) := by
  obtain ⟨X,K,L,e,f,o,r,du,_,_,_,ex,_,_,prod,dec,_,gap,d,a,_,two,_,aa,_,_,bad⟩ := dr_fourth_closed
  have ra := (product_axes aa).1
  have miss : ¬ ∃ z, Times (Links K) e f z z a := by
    intro sq
    obtain ⟨i,j,ni,w,al⟩ := (dr_swap_iff r).mpr sq
    exact bad ⟨i,j,ni,w,j,al,fun _ => Iff.rfl⟩
  obtain ⟨x,rx,t,nx,no⟩ := ev_obstruction r ra miss
  have ab : Abelian (Links K) e f := (geometry r).2.2.1
  exact ⟨X,K,L,e,f,o,a,d,x,r,(ev_rebuilt r).1,du,ex,prod,dec,gap,two,aa,t,rx,nx,no,
    fun h => miss ((ev_square_iff r.spine ab).mp h a ra)⟩

#print axioms ev_closed
#print axioms ev_real_closed
#print axioms ev_gap_closed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
