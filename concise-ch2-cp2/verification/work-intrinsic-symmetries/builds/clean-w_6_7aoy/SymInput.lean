import SymSeparate
import SymWindow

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
variable {Y : Type} {R : Y → Y → Prop} {l j' q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {k s : X}

namespace SymmetryTest
open RankTest
open MotionTest
open ReflectionTest
open Marks
open Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)


/- A readout need only fit inside the two alternatives at a column.
   Neither an endpoint nor a unique output is specified. -/
def CheckedColumn (F : X → X → X) (e o z : X) :=
  let P := Links (Entries F)
  Same P e o z ∨ ∃ U, RankTest.Readout F e o U ∧
    (∃ y, Window F e o U o y) ∧
    ∀ y a, Window F e o U o y → Radial P e a → F a y=o → Same P e a z ∨ F a z=o

def PreservesRows (F : X → X → X) (e o : X) :=
  ∀ x y, F x y=o → ∃ z, F x z=o ∧ CheckedColumn F e o z

def Reproduction (F : X → X → X) (e o : X) :=
  (∀ U, RankTest.Readout F e o U → ∃ c y, Window F e o U c y) ∧ PreservesRows F e o

def Test (F : X → X → X) (e f o : X) :=
  LocalReturn F e f o ∧ Reproduction F e o

theorem checked_iff (F : X → X → X) (r : ReturnsAt (Entries F) e f o) (z : X) :
    CheckedColumn F e o z ↔ Tested F e o z := by
  have p := r.spine
  constructor
  · rintro (quiet|⟨U,h,⟨y,win⟩,fit⟩)
    · exact .inl quiet
    obtain ⟨a,l,hit⟩ := (observed_iff F r).mp ((window_iff F r).mp win)
    obtain ⟨x,v,g⟩ := p.cover z
    refine .inr ⟨U,a,h,fit y a win (surviving_contact F r l).1 hit,
      edge_unique_at F r h a l g.1 ?_⟩
    intro b t
    obtain ⟨rb,u,cell,seen⟩ := surviving_contact F r t
    rcases fit u b ((window_iff F r).mpr seen) rb cell with same|inc
    · have g' : Grid (Links (Entries F)) e f b v z := ⟨rb,g.2.1,same,g.2.2.2⟩
      exact .inl (p.incidence.coords p.moves g' g (fun _ => Iff.rfl)).1
    exact .inr ((g.2.2.1 b rb).mpr (p.symmetric ((zero_cell F r _ _).mp inc)))
  rintro (quiet|⟨U,a,h,fit,one⟩)
  · exact .inl quiet
  have l := (one a).mpr rfl
  obtain ⟨ra,y,_,seen⟩ := surviving_contact F r l
  have exactRow := (window_sole F r ra (survives_unit r l).1).mpr one
  refine .inr ⟨U,h,⟨y,(window_iff F r).mpr seen⟩,?_⟩
  intro u b win rb cell
  obtain rfl := pin_column F r ra rb ((exactRow u).mp win) cell
  exact fit

theorem axis_iff (F : X → X → X) (r : ReturnsAt (Entries F) e f o) :
    PreservesRows F e o ↔ AxisTest F e o := by
  apply Iff.trans _ (rows_iff F r)
  constructor
  · intro h x y cell
    obtain ⟨z,hit,t⟩ := h x y cell
    exact ⟨z,hit,(checked_iff F r z).mp t⟩
  intro h x y cell
  obtain ⟨z,hit,t⟩ := h x y cell
  exact ⟨z,hit,(checked_iff F r z).mpr t⟩

theorem every_column (F : X → X → X) (r : ReturnsAt (Entries F) e f o) :
    PreservesRows F e o ↔ ∀ z, CheckedColumn F e o z :=
  ⟨fun h z => (checked_iff F r z).mpr (tested_all F r ((axis_iff F r).mp h) z),
   fun h _ y t => ⟨y,t,h y⟩⟩

theorem recover (F : X → X → X) (r : ReturnsAt (Entries F) e f o) :
    Reproduction F e o ↔ RankTest.UnitLaw F e o :=
  ⟨fun h => ⟨fun U t => (window_survival F r).mp (h.1 U t),(axis_iff F r).mp h.2⟩,
   fun h => ⟨fun U t => (window_survival F r).mpr (h.1 U t),(axis_iff F r).mpr h.2⟩⟩

theorem criterion (F : X → X → X) : Test F e f o ↔ RankTest.Test F e f o :=
  ⟨fun h => ⟨h.1,(recover F ((ReflectionTest.local_iff F).mp h.1)).mp h.2⟩,
   fun h => ⟨h.1,(recover F ((ReflectionTest.local_iff F).mp h.1)).mpr h.2⟩⟩

#print axioms CheckedColumn
#print axioms PreservesRows
#print axioms Reproduction
#print axioms Test
#print axioms checked_iff
#print axioms axis_iff
#print axioms every_column
#print axioms recover
#print axioms criterion
end SymmetryTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
