import ExtendRedo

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

namespace ExtensionTest
open SymmetryTest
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


/- The origin column alone cannot distinguish shifts because both
   motions fix the origin. Instead test one incidence at the unit. -/
theorem redo_partner (F : X → X → X) (r : ReturnsAt (Entries F) e f o) :
    ∃ t, Radial (Links (Entries F)) e t ∧ F e t=o := by
  obtain ⟨t,rt,tag⟩ := Marks.total r.source.diagonal.tests (x:=e) (.inl rfl)
  exact ⟨t,rt,(zero_cell F r _ _).mpr (tag.resolve_right (fun h => r.spine.unit h.1))⟩

/- Mix two candidate meetings in one chart. The first gives the left
   image of e. The second supplies the right image of its partner t.
   If no new output arises there, the two shifted values lie on the
   same polar column and must be equal. -/
theorem redo_rigid (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (run : AxisRun (Links (Entries F)) e U) (et : F e t=o)
    (single : ∀ z, Redo (Entries F) e U e t z → z=o)
    (hx : Intersects (Links (Entries F)) e U x)
    (hy : Intersects (Links (Entries F)) e U y) : x=y := by
  have p := r.spine
  have d := r.source.diagonal.tests
  have source := (axis_run d).mp run
  obtain ⟨c,a,b,_,sx,sy,na,nb⟩ :=
    shared_shift r (Escape.run_radial d source hx) (Escape.run_radial d source hy)
  obtain ⟨_,_,g,ga⟩ := shift_pair r sx na
  obtain ⟨_,_,h,hb⟩ := shift_pair r sy nb
  obtain ⟨v,hv⟩ := h.2.1.1 t
  have av : F a v=o := single (F a v)
    ⟨c,a,v,(keep_pair g ga sx hx).1 _ _ ga,(keep_pair h hb sy hy).2 _ _ hv,rfl⟩
  have bv : F b v=o := (h.2.2 hb hv o).1.mp et
  obtain rfl := pin_column F r (pin_image p g ga ga).1 (pin_image p h hb hb).1 av bv
  have plus := p.incidence.projective_plus p.moves
  exact (Seed.moves p.incidence p.moves).cancel p.origin
    ((plus _ _ _).mp sx) ((plus _ _ _).mp sy)

/- Varying the column instead of the output, only the zero label is
   needed. Pull a polar partner back by the second right motion. -/
theorem redo_zero_rigid (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (run : AxisRun (Links (Entries F)) e U)
    (sound : ∀ t, Redo (Entries F) e U e t o → F e t=o)
    (hx : Intersects (Links (Entries F)) e U x)
    (hy : Intersects (Links (Entries F)) e U y) : x=y := by
  have p := r.spine
  have d := r.source.diagonal.tests
  have source := (axis_run d).mp run
  obtain ⟨c,a,b,_,sx,sy,na,nb⟩ :=
    shared_shift r (Escape.run_radial d source hx) (Escape.run_radial d source hy)
  obtain ⟨_,_,g,ga⟩ := shift_pair r sx na
  obtain ⟨_,_,h,hb⟩ := shift_pair r sy nb
  have ra := (pin_image p g ga ga).1
  obtain ⟨v,_,tag⟩ := Marks.total d ra
  have av := (zero_cell F r _ _).mpr (tag.resolve_right (fun z => na z.1))
  obtain ⟨t,hv⟩ := h.2.1.2.1 v
  have et := sound t
    ⟨c,a,v,(keep_pair g ga sx hx).1 _ _ ga,(keep_pair h hb sy hy).2 _ _ hv,av⟩
  have bv : F b v=o := (h.2.2 hb hv o).1.mp et
  obtain rfl := pin_column F r ra (pin_image p h hb hb).1 av bv
  have plus := p.incidence.projective_plus p.moves
  exact (Seed.moves p.incidence p.moves).cancel p.origin
    ((plus _ _ _).mp sx) ((plus _ _ _).mp sy)

theorem redo_cell_iff (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (run : AxisRun (Links (Entries F)) e U) (et : F e t=o) :
    (∀ z, F e t=z ↔ Redo (Entries F) e U e t z) ↔ Regular (Entries F) e U := by
  constructor
  · intro eq
    obtain ⟨s,hit⟩ := redo_hit r ((eq o).mp et) (.inl r.spine.unit)
    exact (regular_iff r run).mpr ⟨s,hit,fun _ h =>
      redo_rigid F r run et (fun z v => ((eq z).mpr v).symm.trans et) h hit⟩
  exact fun reg => redo_of_regular r run reg e t

theorem redo_row_iff (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (run : AxisRun (Links (Entries F)) e U) :
    (∀ t, F e t=o ↔ Redo (Entries F) e U e t o) ↔ Regular (Entries F) e U := by
  constructor
  · intro eq
    obtain ⟨t,_,et⟩ := redo_partner F r
    obtain ⟨s,hit⟩ := redo_hit r ((eq t).mp et) (.inl r.spine.unit)
    exact (regular_iff r run).mpr ⟨s,hit,fun _ h =>
      redo_zero_rigid F r run (fun q => (eq q).mpr) h hit⟩
  exact fun reg t => redo_of_regular r run reg e t o

theorem redo_iff (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (run : AxisRun (Links (Entries F)) e U) :
    Agree (Entries F) (Redo (Entries F) e U) ↔ Regular (Entries F) e U := by
  obtain ⟨t,_,et⟩ := redo_partner F r
  exact ⟨fun g => (redo_cell_iff F r run et).mp (g e t),redo_of_regular r run⟩

#print axioms redo_partner
#print axioms redo_rigid
#print axioms redo_zero_rigid
#print axioms redo_cell_iff
#print axioms redo_row_iff
#print axioms redo_iff
end ExtensionTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
