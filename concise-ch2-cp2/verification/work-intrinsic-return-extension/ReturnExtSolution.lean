import ReturnExtOne
import ReturnExtRigid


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

/-- Recover the two tables with every label carried through a
    single chart correspondence. No thermal law, scalar operation,
    phase or point-name separation occurs in the input. -/
theorem ex_solution (g : ir_base Q e o) (h : ex_sync Q e o) :
    ∃ (Y : Type) (R : Y → Y → Prop) (G : X → Y → Prop) (E F O : Y) (st : Start R E F O),
      let K := Dual R E true
      let L := Dual R E false
      let p := (sx_dual st).1.spine
      Bridge Q R G ∧ G e E ∧ G o O ∧ (∀ p q, SameRow R p q → p=q) ∧
      (∀ sign, ir_carry G (Dual Q e sign) (Dual R E sign)) ∧
      Partners K L E F O ∧ IntrinsicChart K E F O ∧ PointLogic K ∧ cl_datum K ∧
      (∀ x, ∃ w, Temperature.Response K E F x 3 2 w) ∧
      (∃ x, mi_grow R x) ∧ mi_two R ∧
      ∃ I, ordered_phase p I ∧ ¬ polar_code_eq (polar_code_star p I) I ∧
        mi_quarter p (I,polar_code_zero p) ∧ ordered_products p (ordered_scale p I) := by
  obtain ⟨Y,R,G,E,F,O,st,d,sep,de,do',pin,r,heat,test⟩ :=
    ex_independent_chart g (ex_weaken h)
  have axis : DistinctAxis R E := fun _ row => sep _ _ row
  have sync := (ex_difference r).mpr ⟨(ex_independent_iff r).mpr heat,test.mp h⟩
  have twice := (ex_sync_law r).mp sync
  have grow := (mi_common_iff r).mp (ex_common r twice)
  obtain ⟨I,ph,live,turn,prod,_⟩ := mi_operators r grow
  have law := ro_move (sx_dual st).2.1.reverse ((ex_law r).mp twice)
  obtain ⟨p,a,c,k⟩ := geometry r
  exact ⟨Y,R,G,E,F,O,st,d,de,do',sep,ir_carry_dual pin axis d de,
    regenerate p a c k ((sx_dual st).2.1.dual E false),
    r.source.intrinsic_chart,r.source.point_logic,ex_table.mpr ⟨datum_full r.datum,twice⟩,
    heat,((mi_binary st).mp law).1,((mi_binary st).mp law).2,I,ph,live,turn,prod⟩

#print axioms ex_solution
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
