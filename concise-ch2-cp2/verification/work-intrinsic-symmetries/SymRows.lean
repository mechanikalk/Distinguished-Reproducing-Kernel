import SymAxis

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


/- Restrict columns by their incidence along the unit axis. A column
   is silent there or is recognized by a single recovered unit image.
   That image either agrees on the axis or meets the column. -/
def Tested (F : X → X → X) (e o z : X) :=
  let P := Links (Entries F)
  Same P e o z ∨ ∃ U a, RankTest.Readout F e o U ∧
    (Same P e a z ∨ F a z=o) ∧ ∀ b, Left (Entries F) e U o e b ↔ b=a

/- No incidence row that had a zero may lose all its zeros when the
   columns are restricted. There is no restriction on the input row. -/
def RowTest (F : X → X → X) (e o : X) :=
  ∀ x y, F x y=o → ∃ z, F x z=o ∧ Tested F e o z

theorem tested_all (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (s : AxisTest F e o) : ∀ z, Tested F e o z := by
  have p := r.spine
  have d := r.source.diagonal.tests
  intro z
  obtain ⟨a,_,g⟩ := p.cover z
  rcases p.split g.1 with za|na
  · obtain rfl := p.pin za
    exact .inl g.2.2.1
  obtain ⟨y,ry,t⟩ := Marks.total d g.1
  have edge := t.resolve_right (fun q => na q.1)
  obtain ⟨U,b,h,m,sole⟩ := s a y g.1 ry ((zero_cell F r _ _).mpr edge)
  refine .inr ⟨U,b,h,?_,sole⟩
  rcases m with rfl|rfl
  · exact .inl g.2.2.1
  exact .inr ((zero_cell F r _ _).mpr (p.symmetric ((g.2.2.1 _ ry).mp edge)))

theorem preserves_zeros (F : X → X → X) (h : ∀ z, Tested F e o z) :
    RowTest F e o := fun _ y cell => ⟨y,cell,h y⟩

theorem tested_pair (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (rx : Radial (Links (Entries F)) e x) (ry : Radial (Links (Entries F)) e y)
    (cell : F x y=o) (hit : F x z=o) (cert : Tested F e o z) :
    ∃ U a, RankTest.Readout F e o U ∧ (a=x ∨ a=y) ∧
      ∀ b, Left (Entries F) e U o e b ↔ b=a := by
  have p := r.spine
  have d := r.source.diagonal.tests
  have xy := (zero_cell F r _ _).mp cell
  have zx := p.symmetric ((zero_cell F r _ _).mp hit)
  rcases cert with quiet|⟨U,a,h,m,sole⟩
  · exact (p.origin _ ((quiet _ rx).mpr zx)).elim
  obtain ⟨_,_,pass,me⟩ := ((sole a).mpr rfl) o (.zero p.origin)
  have ra := (pin_image p pass.1 me me).1
  refine ⟨U,a,h,?_,sole⟩
  rcases m with same|az
  · have xa := p.symmetric ((same _ rx).mpr zx)
    exact .inr (Marks.unique d rx ra ry (.inl xa) (.inl xy))
  obtain ⟨_,_,g⟩ := p.cover z
  have za := p.symmetric ((zero_cell F r _ _).mp az)
  have pr := g.2.2.1
  exact .inl (Marks.unique d g.1 ra rx (.inl ((pr _ ra).mpr za)) (.inl ((pr _ rx).mpr zx)))

theorem rows_iff (F : X → X → X) (r : ReturnsAt (Entries F) e f o) :
    RowTest F e o ↔ AxisTest F e o := by
  constructor
  · intro h x y rx ry cell
    obtain ⟨z,hit,cert⟩ := h x y cell
    exact tested_pair F r rx ry cell hit cert
  exact fun s => preserves_zeros F (tested_all F r s)

theorem rows_total (F : X → X → X) (r : ReturnsAt (Entries F) e f o) :
    RowTest F e o ↔ ∀ z, Tested F e o z :=
  ⟨fun h => tested_all F r ((rows_iff F r).mp h),preserves_zeros F⟩

#print axioms Tested
#print axioms RowTest
#print axioms tested_all
#print axioms preserves_zeros
#print axioms tested_pair
#print axioms rows_iff
#print axioms rows_total
end SymmetryTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
