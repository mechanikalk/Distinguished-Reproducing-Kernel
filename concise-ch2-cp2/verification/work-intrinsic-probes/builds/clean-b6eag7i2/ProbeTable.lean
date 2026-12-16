import ProbeFull

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l m j' p q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {d g k s : X}

namespace Probes
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

/- Read individual columns of the supplied table. Here the column
   evaluator may depend on the particular column, inside an existential.
   No map choosing evaluators for all columns is used. -/
def Reads (K : X → X → X → Prop) (y : X) :=
  ∃ F : X → X, ∀ x, K x y (F x)

def Entries (F : X → X → X) (x y z : X) := F x y = z

theorem three_probes_suffice (w : WholeComparison K) (g : RealizesKernel Q e f i K) :
    ∃ a b c, NegativeProbe Q e f i (coef 0) a ∧ NegativeProbe Q e f i (coef 1) b ∧
      NegativeProbe Q e f i (coef 2) c ∧
      (Reads K a → Reads K b → Reads K c → Basis.Full Q e f i ∧ Flow.ClosedTable K) := by
  have h := g.1
  have sw := realized_sweep w g
  have p := panel_of_three h
  have give {n : Nat} {y : X} (hy : NegativeProbe Q e f i (coef n) y)
      (v : Reads K y) : Column Q e f i n := by
    obtain ⟨F,d⟩ := v
    exact column_of_table h n y hy ⟨F,fun x =>
      (p.dual_iff true x y _).mpr ((g.2 x y _).mp (d x))⟩
  obtain ⟨a,ha⟩ := negative_probe h (coef 0)
  obtain ⟨b,hb⟩ := negative_probe h (coef 1)
  obtain ⟨c,hc⟩ := negative_probe h (coef 2)
  refine ⟨a,b,c,ha,hb,hc,fun va vb vc => ?_⟩
  have d := three_columns_full h sw (give ha va) (give hb vb) (give hc vc)
  exact ⟨d,(closed_whole_realized.mpr ⟨_,_,_,_,g,d.limits⟩).1⟩

theorem read_full (w : WholeComparison K) (g : RealizesKernel Q e f i K)
    (read : ∀ y, Reads K y) : Basis.Full Q e f i ∧ Flow.ClosedTable K := by
  obtain ⟨a,b,c,_,_,_,close⟩ := three_probes_suffice w g
  exact close (read a) (read b) (read c)

theorem read_iff (read : ∀ y, Reads K y) :
    Flow.ClosedTable K ∧ WholeComparison K ↔
      WholeComparison K ∧ ∃ Q e f i, RealizesKernel Q e f i K := by
  constructor
  · rintro ⟨d,w⟩
    obtain ⟨_,_,_,_,g⟩ := closed_compact d (whole_no_pole w)
    exact ⟨w,_,_,_,_,g⟩
  rintro ⟨w,_,_,_,_,g⟩
  exact ⟨(read_full w g read).2,w⟩

theorem read_return_iff (read : ∀ y, Reads K y) :
    Flow.ClosedTable K ∧ WholeComparison K ↔
    ∃ e f o i, let P := Links K
      ReturnsAt K e f o ∧ TwinRepresentative P e f ∧ Restore (meaning P e f i) 1 := by
  constructor
  · intro d
    obtain ⟨e,f,o,i,r,twin,grid,_⟩ := closed_return_iff.mp d
    exact ⟨e,f,o,i,r,twin,grid⟩
  rintro ⟨e,f,o,i,r,twin,grid⟩
  have h := ((restore_grid_source_iff r.source twin).mp grid).geometry
  exact (read_iff read).mpr ⟨comparison_one.mpr ⟨_,_,_,r⟩,_,_,_,_,(realization_iff_three r).mpr h⟩

theorem entries_read (F : X → X → X) (y : X) : Reads (Entries F) y :=
  ⟨fun x => F x y,fun _ => rfl⟩

theorem function_criterion (F : X → X → X) :
    Flow.ClosedTable (Entries F) ∧ WholeComparison (Entries F) ↔
    ∃ e f o i, let K := Entries F
      let P := Links K
      OrbitSource K e f o ∧ HasReturn P K e f o ∧
      TwinRepresentative P e f ∧ Restore (meaning P e f i) 1 := by
  apply (read_return_iff (entries_read F)).trans
  constructor
  · rintro ⟨e,f,o,i,r,twin,grid⟩
    exact ⟨e,f,o,i,r.source,(orbit_selection.mp r).2.1,twin,grid⟩
  rintro ⟨e,f,o,i,src,ret,twin,grid⟩
  exact ⟨e,f,o,i,orbit_selection.mpr ⟨src,ret,fun _ _ u v => Eq.trans (Eq.symm u) v⟩,twin,grid⟩

#print axioms Reads
#print axioms Entries
#print axioms three_probes_suffice
#print axioms read_full
#print axioms read_iff
#print axioms read_return_iff
#print axioms entries_read
#print axioms function_criterion
end Probes
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
