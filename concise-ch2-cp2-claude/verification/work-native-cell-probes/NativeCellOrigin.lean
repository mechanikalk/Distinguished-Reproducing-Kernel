import NativeCellProfiles
import NativeCellOne

/-! For the generated table it suffices to test an incidence inclusion and the common labels of a single row. -/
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

def OriginTest (Q : X → X → Prop) (e f o : X) :=
  let K := Recorded Q e f
  MotionCore Q e f o ∧ (∃ M, Slide Q f M ∧ M o e) ∧
    (∀ x y, KernelEdges K x y → Q x y) ∧
    ∀ z w, ConstantRow K o z → ConstantRow K o w → Same Q e z w

def HasOriginTest (Q : X → X → Prop) := ∃ e f o, OriginTest Q e f o

theorem origin_test : OriginTest Q e f o ↔ Replays Q e f o := by
  constructor
  · rintro ⟨m,s,j,d⟩
    have p := inclusion_spine m s (fun _ _ _ r => r) j
    have c := seed_row p (generated_stable Q e f).seed
    refine ⟨m,s,?_⟩
    intro a z ra g v
    have k := j a e ⟨o,z,g,v⟩
    exact p.symmetric ((d e z c v a ra).mp (p.symmetric k))
  intro h
  have a := (extends_iff.mpr (local_bootstrap.mp h).1)
  refine ⟨h.1,h.2.1,a.2.2.2.1,?_⟩
  intro z w r t
  obtain rfl := a.pin (r o) (t o)
  exact fun _ _ => Iff.rfl

theorem origin_state : OriginTest Q e f o ↔ ColumnState Q e f o (Recorded Q e f) :=
  origin_test.trans local_bootstrap

theorem origin_cells : HasOriginTest Q ↔ HasCells Q := by
  refine Iff.trans ?_ (has_cells.trans unmarked_columns).symm
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => origin_state

theorem origin_self (h : OriginTest Q e f o) : TestsItself (Recorded Q e f) e f o :=
  tests_state.mpr (column_state.mpr ((origin_state.mp h).1.under (origin_state.mp h).2.1))

theorem failure_at_one (h : OriginTest Q e f o) :
    ∃ K, Subtable (Recorded Q e f) K ∧ Equivalent Q (KernelEdges K) ∧ PivotTest Q e K ∧
      ¬ CrossTest Q e f K ∧ ¬ TestsItself K e f o := by
  have d := origin_test.mp h
  obtain ⟨K,i,g,t,n⟩ := one_insufficient d
  refine ⟨K,i,g,t,fun r => n (cross_cells.mp ⟨d.1,d.2.1,i,fun x y => (g x y).mpr,r⟩).2.2.2.2,?_⟩
  intro b
  have l := (tests_state.mp b).1.under (show Equivalent (KernelEdges K) Q from
    fun x y => (g x y).symm)
  exact n (cells_iff.mpr l).2.2.2.2

#print axioms OriginTest
#print axioms HasOriginTest
#print axioms origin_test
#print axioms origin_state
#print axioms origin_cells
#print axioms origin_self
#print axioms failure_at_one
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
