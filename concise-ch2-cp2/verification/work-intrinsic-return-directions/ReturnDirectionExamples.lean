import ReturnDirectionFixed
import ReturnDirectionFourth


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

/-- The same table and its partner both pass. One exhaustive
    sequence of finite sets is enough for every finite batch. -/
theorem dr_closed :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X) (A : Nat → X → Prop),
      ReturnsAt K e f o ∧ dr_law K ∧ dr_spectral K ∧ dr_spectral (sh_table K) ∧
      (∀ M N, dr_pair K M N ↔ dr_pair (sh_table K) M N) ∧
      (∀ S : X → Prop, Batch S → ∃ m, ∀ n, m ≤ n → ∀ x, S x → A n x) ∧
      (∀ n, Batch (A n) ∧ cl_larger K (A n) (A (n+1))) := by
  obtain ⟨X,K,_,_,A,g,_,_,_,cover,grow,_⟩ := it_closed
  obtain ⟨e,f,o,r,_⟩ := dr_kernels g.1
  have h := dr_fixed.mpr g
  have all := (dr_restricted r).mp h.2
  exact ⟨X,K,e,f,o,A,r,h,all,(dr_polar_test (sh_partner r)).mp all,
    fun _ _ => dr_partners (sh_partner r),cover,fun n => ⟨(grow n).1,(grow n).2.1⟩⟩

/-- The real example has all the 3/2 responses but fails already
    for a simultaneous quarter-turn on both signed tables. -/
theorem dr_real_closed :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o a : X) (M : X → X → Prop),
      ReturnsAt K e f o ∧ Expands K K ∧ (∀ u, dg_uniform K u ↔ u=e) ∧
      (∀ x, ∃ w, Temperature.Response K e f x 3 2 w) ∧
      Plus (Links K) e f e a o ∧ M=dr_swap (Links K) e f a ∧
      dr_pair K M M ∧ dr_pair (sh_table K) M M ∧ dr_turn (Links K) M ∧
      ¬ dr_invariant (Links K) M ∧ ¬ dr_invariant (Links (sh_table K)) M := by
  obtain ⟨X,K,e,f,o,r,ex,_,heat,_,no,_⟩ := cl_real
  have p := r.spine
  obtain ⟨a,neg⟩ := (Seed.moves p.incidence p.moves).solve p.origin (.inl rfl) (zero_axis p.origin)
  obtain ⟨pair,turn,_⟩ := dr_quarter r neg
  have bad := fun h => no e p.unit ((dr_quarter_cycle r neg).mp h)
  have du := sh_partner r
  exact ⟨X,K,e,f,o,a,_,r,ex,dg_uniform_iff r,heat,neg,rfl,pair,(dr_partners du).mp pair,
    turn,bad,fun h => bad ((dr_polar_dir du).mpr h)⟩

/-- The second obstruction survives the product cycle and a common
    unit. The same failing test is visible from either polarity. -/
theorem dr_gap_closed :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o : X) (r : ReturnsAt K e f o),
      Partners K L e f o ∧ Expands K K ∧ (∀ u, dg_uniform K u ↔ u=e) ∧
      (∃ D, ordered_products r.spine D) ∧
      (∀ i j, Temperature.Decays K e f i j ↔ j < i) ∧
      (∀ w, ¬ Temperature.Response K e f e 3 2 w) ∧
      ¬ dr_test K ∧ ¬ dr_spectral L ∧ ¬ it_patch K (UnitInterior (Links K)) := by
  obtain ⟨X,K,L,e,f,o,r,du,_,_,un,ex,_,_,prod,dec,_,miss,_,_,_,_,fa,_,_,p,no⟩ :=
    dr_fourth_closed
  have bad := fun t : dr_spectral K => no (t _ _ p)
  exact ⟨X,K,L,e,f,o,r,du,ex,un,prod,dec,miss,
    fun t => no (t _ _ ((dr_both r).mpr p) (dr_exchange r fa.1)),
    fun s => bad ((dr_polar_test du).mpr s),fun h => bad (dr_eigen r ((it_ball_iff r).mp h))⟩

#print axioms dr_closed
#print axioms dr_real_closed
#print axioms dr_gap_closed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
