import SymInput
import SymScalars
import SymParity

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


/- A reversal exchanges the two phase marks. A property respecting
   every unmarked correspondence must agree on them. -/
theorem invariant_phase (r : ReturnsAt K e f o) (ij : Adjoint (Links K) e f i j)
    (B : X → Prop) (inv : ∀ D, Corresponds D K K → ∀ x y, D x y → (B x ↔ B y)) :
    B i ↔ B j := inv _ (mirror_graph r).1 i j (adjoint_motion r.spine ij)

theorem intrinsic_marks (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (t : ReturnsAt (Entries F) x y z) : e=x ∧ o=z := by
  have h : RealizesTable (Links (Entries F)) e f o (Entries F) := ⟨r.datum,datum_links r.datum⟩
  have k : RealizesTable (Links (Entries F)) x y z (Entries F) := ⟨t.datum,datum_links t.datum⟩
  exact ⟨((state_iff h k).mp (corresponds_identity _)).2,t.spine.pin r.spine.origin⟩

theorem from_rows (F : X → X → X) (l : LocalReturn F e f o)
    (rows : PreservesRows F e o) :
    let K := Entries F
    let P := Links K
    (∀ x y z, LocalReturn F x y z → e=x ∧ o=z) ∧
    (∀ z, CheckedColumn F e o z) ∧
    (∀ x, Radial P e x ↔ ∀ D, Corresponds D K K → Transport K D → ∀ y, D x y → x=y) ∧
    (∀ x, Fixed K x ↔ Adjoint P e f x x) ∧
    (∀ x y, Fixed K (F x y) ↔ F x y=F y x) ∧
    (∀ x y z, (∃ D, Corresponds D K K ∧ D (F x y) z) ↔ z=F x y ∨ z=F y x) ∧
    (∀ D, Corresponds D K K ↔ D e e ∧ (Transport K D ∨ Crosses K D)) ∧
    (∀ D, Corresponds D K K → ∃ b, OrderBit K D b ∧ ∀ c, OrderBit K D c → c=b) ∧
    (∀ b, ∃ D, Corresponds D K K ∧ OrderBit K D b) ∧
    (∀ D M b c, OrderBit K D b → OrderBit K M c → OrderBit K (Chain D M) (Bool.xor b c)) ∧
    (∀ D, Corresponds D K K → ∀ x y u v, D x u → D y v → F x y ≠ F y x →
      (Transport K D ↔ F x y=F u v) ∧ (Crosses K D ↔ F x y=F v u)) ∧
    (∃ x, F x e ≠ F e x) ∧
    (∃ i j, i≠j ∧ Plus P e f i j o ∧ Adjoint P e f i j ∧ PlaneAt P e f o i e ∧
      PlaneAt P e f o j e ∧ (∀ x y, F (F x y) (F y x)=o ↔ F x y=i ∨ F x y=j) ∧
      (∀ B : X → Prop, (∀ D, Corresponds D K K → ∀ x y, D x y → (B x ↔ B y)) → (B i ↔ B j)) ∧
      (∀ a b c d, (∃ x, FourReadings P e f i x a b c d) ↔
        Fixed K a ∧ Fixed K b ∧ Fixed K c ∧ Fixed K d) ∧
      ∀ D, Corresponds D K K → D f f →
        (D i i ∨ D i j) ∧ ¬ (D i i ∧ D i j) ∧
        (D i i ↔ ∀ x y, D x y → SameRow P x y) ∧
        (D i j ↔ ∀ x y, D x y → Twin P e f x y)) ∧
    Fixed K o ∧ Fixed K e ∧ o ≠ e ∧
    (∀ x y, Fixed K x → Fixed K y →
      (∃ z, Fixed K z ∧ Plus P e f x y z) ∧
      (∃ z, Fixed K z ∧ Plus P e f y z x) ∧
      (∃ z, Fixed K z ∧ Times P e f x y z)) ∧
    ∀ x, Fixed K x → x≠o → ∃ y, Fixed K y ∧ Times P e f x y e ∧ Times P e f y x e ∧
      ∀ z, Times P e f x z e → z=y := by
  intro K P
  have r := (ReflectionTest.local_iff F).mp l
  have s := (axis_iff F r).mp rows
  obtain ⟨i,j,ne,add,ij,pi,pj,phase,labels⟩ := RankTest.two_labels F r (axis_roots F r s).1
  have gen : Generator P e i := (RankTest.phase_labels F r i).mpr ((phase i).mpr (.inl rfl))
  refine ⟨fun _ _ _ h => intrinsic_marks F r ((ReflectionTest.local_iff F).mp h),
    (every_column F r).mp rows,radial_iff_fixed F r,fixed_iff F r s,fixed_cells F r s,
    cell_orbit F r s,fun _ => label_order F r s,fun _ => unique_bit F r s,both_bits r,
    fun _ _ _ _ => compose_bit,fun _ g _ _ _ _ => one_cell F r s g,ordered_witness F r s,
    ⟨i,j,ne,add,ij,pi,pj,labels,invariant_phase r ij,fixed_coordinates F r s pi,?_⟩,
    fixed_arithmetic F r s⟩
  intro D g df
  obtain ⟨d,de⟩ := (graph_iff r).mp g
  exact frame_actions F r s d de df gen ij

#print axioms invariant_phase
#print axioms intrinsic_marks
#print axioms from_rows
end SymmetryTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
