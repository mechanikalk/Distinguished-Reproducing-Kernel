import NativeCellOrigin

/-! A self-tested table and its two projective readings. Decoding repeats the same tests on the reconstructed table. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

def BothTables (K L : X → X → X → Prop) (e f o : X) :=
  TestsItself K e f o ∧ Agree L (ReverseValue (KernelEdges K) e K)

def CellRecovery (Q : X → X → Prop) (e f o : X) (K A : X → X → X → Prop) :=
  ColumnRecovery Q e f o K A ∧ BothTables (FromColumn A) (ColumnPartner A) e f o ∧
    OriginTest (Flow.Contact A) e f o ∧
    ∀ P, ColumnSteps (Flow.Contact A) P → ExtendsCells P e f o K

theorem cell_self (h : ExtendsCells Q e f o K) : TestsItself K e f o :=
  tests_iff.mpr (cells_iff.mpr ((extends_iff.mp h).under (extends_iff.mp h).both.1))

theorem both_tables : BothTables K L e f o ↔ MatchedPair K L e f o :=
  and_congr (tests_iff.trans cells_iff) Iff.rfl

theorem TestsItself.unique (h : TestsItself K e f o) (j' : TestsItself L e i j)
    (g : Equivalent (KernelEdges K) (KernelEdges L)) : o=j ∧ Agree K L :=
  let t := ((tests_state.mp h).1.under g).unique (tests_state.mp j').1
  ⟨t.1,t.2.1⟩

theorem cell_recovery (h : ExtendsCells Q e f o K) (v : OneColumn Q e f A) :
    CellRecovery Q e f o K A := by
  have r := extends_iff.mp h
  have c := column_recovery r v
  have b := c.2.2.2.2.1
  have k := r.under c.1
  refine ⟨c,both_tables.mpr ⟨b.under b.both.1,?_⟩,
    origin_test.mpr (extends_iff.mpr k).replays,fun P p =>
      extends_iff.mpr (k.under (steps_edges p))⟩
  have a := c.1
  have u := b.under b.both.1
  intro x y z
  exact (c.2.2.2.2.2.1 x y z).trans ((r.both.2.2 x y z).trans
    ((a.dual e false x y z).trans ((b.both.1.dual e false x y z).trans (u.both.2.2 x y z).symm)))

structure CellState (Q : X → X → Prop) (e f o : X) (K : X → X → X → Prop) : Prop where
  extendsCells : ExtendsCells Q e f o K
  self : TestsItself K e f o
  origin : OriginTest Q e f o
  full : ColumnState Q e f o K
  values : ∀ x y, ∃ z, K x y z ∧ ∀ w, K x y w → z=w
  probes : ∀ x y t, PossibleHit Q K x y t ↔ RequiredHit Q K x y t
  quadrance : CellRecovery Q e f o K (ColumnQ Q e f)
  spread : CellRecovery Q e f o K (ColumnT Q e f)
  either : ∀ A, OneColumn Q e f A → CellRecovery Q e f o K A

theorem cell_state : CellState Q e f o K ↔ ExtendsCells Q e f o K :=
  ⟨fun h => h.extendsCells,fun h =>
    ⟨h,cell_self h,origin_test.mpr h.replays,column_state.mpr (extends_iff.mp h),h.unique,cell_hits h,
      cell_recovery h (.inl fun _ _ _ => Iff.rfl),cell_recovery h (.inr fun _ _ _ => Iff.rfl),
      fun _ => cell_recovery h⟩⟩

theorem cell_bootstrap : TestsItself K e f o ↔ CellState (KernelEdges K) e f o K :=
  tests_iff.trans (cross_cells.symm.trans cell_state.symm)

theorem cell_repeat : HasOriginTest Q ↔ ∀ P, ColumnSteps Q P → Equivalent Q P ∧ HasOriginTest P ∧
    ∀ e f o K, ExtendsCells Q e f o K → CellState P e f o K := by
  constructor
  · intro h P m
    have g := steps_edges m
    obtain ⟨_,_,_,_,r⟩ := origin_cells.mp h
    have k := (cells_iff.mp r).under g
    exact ⟨g,origin_cells.mpr ⟨_,_,_,_,cells_iff.mpr k⟩,fun _ _ _ _ c =>
      cell_state.mpr (extends_iff.mpr ((extends_iff.mp c).under g))⟩
  exact fun h => (h Q (fun _ a _ => a)).2.1

theorem cell_from_origin : OriginTest Q e f o ↔ CellState Q e f o (Recorded Q e f) :=
  origin_state.trans (column_state.trans (extends_iff.symm.trans cell_state.symm))

#print axioms BothTables
#print axioms CellRecovery
#print axioms cell_self
#print axioms both_tables
#print axioms TestsItself.unique
#print axioms cell_recovery
#print axioms CellState
#print axioms cell_state
#print axioms cell_bootstrap
#print axioms cell_repeat
#print axioms cell_from_origin
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
