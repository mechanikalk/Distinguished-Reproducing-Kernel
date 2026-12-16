import ContactColumns
import ContactLiftUnit
import ContactLiftObservation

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
variable {k s : X}

namespace ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

variable {B' : Flag Q e f → Flag Q e f → Flag Q e f → Prop}
variable (d : DualTests Q e f o)
variable (g : RowGraph Q e f o A)
variable (gf : RowGraph (FlagPlane Q e f) (east d.1.geometry.spine) (north d.1.geometry.spine)
  (center d.1.geometry.spine) B')
include d g gf

/- The paired output requirement is exactly ordinary live output on
   the plane of flags. This is an equivalence even without a motion on X. -/
theorem lift_column (y : Flag Q e f) :
    Readings.Compatible (FlagPlane Q e f) (east d.1.geometry.spine) B' y ↔
      ColumnWitness Q e f A y.point := by
  have h := d.1.geometry
  have p := h.spine
  have df := flag_tests d
  have lft := flag_lift p
  have axis {i : X} (gi : Generator Q e i) : Radial Q e i := by
    obtain ⟨_,ai,_⟩ := generator_phase p h.anchor (dilation_order p h.anchor d.2) gi
    exact ai.radial
  constructor
  · rintro ⟨V,⟨⟨i,gi,pr⟩,speed,live⟩,veto⟩
    have gen := (flag_generator_iff d df i).mp gi
    obtain ⟨U,printed,uv⟩ := descend_printed lft p (ae:=east p) (ai:=i) rfl (axis gen) pr
    have paired := (lift_paired_iff p uv (fun _ _ _ u =>
      printed_radial p (axis gen) printed u)).mp live
    refine ⟨_,U,gen,printed,(lift_fast_iff lft p (ae:=east p) rfl uv).mp speed,paired,?_⟩
    intro z bad seen
    obtain ⟨w,rfl⟩ := lft.onto z
    exact veto w bad ((flag_observed_iff d df g gf uv w).mpr seen)
  rintro ⟨i,U,gen,pr,speed,paired,veto⟩
  obtain ⟨j,rfl⟩ := lft.onto i
  have lift := lift_printed lft p (ae:=east p) (ai:=j) rfl (axis gen) pr
  let V : Flag Q e f → Flag Q e f → Prop := Pull U Flag.point
  have uv : ∀ n x : Flag Q e f, V n x ↔ U n.point x.point := fun _ _ => Iff.rfl
  have live := (lift_paired_iff p uv (fun _ _ _ u => printed_radial p (axis gen) pr u)).mpr paired
  exact ⟨V,⟨⟨j,(flag_generator_iff d df j).mpr gen,lift⟩,
    (lift_fast_iff lft p (ae:=east p) rfl uv).mpr speed,live⟩,
    fun z bad seen => veto z.point bad ((flag_observed_iff d df g gf uv z).mp seen)⟩

theorem lift_columns :
    Readings.Contacts (FlagPlane Q e f) (east d.1.geometry.spine) B' ↔ Columns Q e f A := by
  have p := d.1.geometry.spine
  have lft := flag_lift p
  have axis := lft.radial_iff (k:=east p) (.inl rfl)
  have v := lift_column d g gf
  constructor
  · intro c x y rx ry xy
    obtain ⟨u,rfl⟩ := lft.onto x
    obtain ⟨w,rfl⟩ := lft.onto y
    exact (c u w ((axis u).mpr rx) ((axis w).mpr ry) xy).imp (v u).mp (v w).mp
  intro c u w ru rw uw
  exact (c u.point w.point ((axis u).mp ru) ((axis w).mp rw) uw).imp (v u).mpr (v w).mpr

#print axioms lift_column
#print axioms lift_columns
end ContactsTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
