import ContactEntry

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
variable {B : X → X → X} {k s : X}

namespace Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

/- Only graphs with a paired live emission are required to have an
   observation. These are exactly the source graphs on the flag plane. -/
def InhabitedReadings (Q : X → X → Prop) (e f : X) (A : X → X → X → Prop) :=
  ∀ i U, Generator Q e i → Printed Q e i U → FastGraph Q e U → PairedLive Q e f U →
    ∃ z, Readings.Observed Q e A U z

theorem inhabited_iff_filled (d : DualTests Q e f o) (g : RowGraph Q e f o A) :
    InhabitedReadings Q e f A ↔ Filled (FlagPlane Q e f) (east d.1.geometry.spine) := by
  have h := d.1.geometry
  have p := h.spine
  have df := flag_tests d
  have hf := df.1.geometry
  have lft := flag_lift p
  have ab : Abelian (FlagPlane Q e f) (east p) (north p) := dilation_order hf.spine hf.anchor df.2
  have m₀ := twin_mobile df (flag_twin d)
  let R := FlagPlane Q e f
  let B' := RowQuadrance R (east p) (north p) (center p)
  have gf : RowGraph R (east p) (north p) (center p) B' := .inl fun _ _ _ => Iff.rfl
  have axis {i : X} (gi : Generator Q e i) : Radial Q e i := by
    obtain ⟨_,ai,_⟩ := generator_phase p h.anchor (dilation_order p h.anchor d.2) gi
    exact ai.radial
  constructor
  · intro inh V src
    obtain ⟨i,gi,pr⟩ := src.1
    have gen := (flag_generator_iff d df i).mp gi
    obtain ⟨U,printed,uv⟩ := descend_printed lft p (ae:=east p) (ai:=i) rfl (axis gen) pr
    have paired := (lift_paired_iff p uv (fun _ _ _ u =>
      printed_radial p (axis gen) printed u)).mp src.2.2
    have fast := (lift_fast_iff lft p (ae:=east p) rfl uv).mp src.2.1
    obtain ⟨z,obs⟩ := inh _ U gen printed fast paired
    obtain ⟨w,rfl⟩ := lft.onto z
    exact ⟨w,(Readings.observed_iff hf gf ab m₀ src).mp ((flag_observed_iff d df g gf uv w).mpr obs)⟩
  intro fill i U gen pr fast paired
  obtain ⟨j,rfl⟩ := lft.onto i
  let V : Flag Q e f → Flag Q e f → Prop := Pull U Flag.point
  have uv : ∀ n x : Flag Q e f, V n x ↔ U n.point x.point := fun _ _ => Iff.rfl
  have printed := lift_printed lft p (ae:=east p) (ai:=j) rfl (axis gen) pr
  have live := (lift_paired_iff p uv (fun _ _ _ u => printed_radial p (axis gen) pr u)).mpr paired
  have src : Source R (east p) V := ⟨⟨j,(flag_generator_iff d df j).mpr gen,printed⟩,
    (lift_fast_iff lft p (ae:=east p) rfl uv).mpr fast,live⟩
  obtain ⟨w,hit⟩ := fill V src
  exact ⟨w.point,(flag_observed_iff d df g gf uv w).mp ((Readings.observed_iff hf gf ab m₀ src).mpr hit)⟩

/- A compatible column at the anchor already supplies a source with a
   unique intersection. That single source suffices for settlement. -/
theorem paired_intrinsic (d : DualTests Q e f o) (g : RowGraph Q e f o A)
    (c : Columns Q e f A) (inh : InhabitedReadings Q e f A) :
    let p := d.1.geometry.spine
    let R := FlagPlane Q e f
    (∃ j, Generator R (east p) j) ∧
      ∀ j, Generator R (east p) j → Basis.Intrinsic R (east p) (north p) j := by
  intro p R
  have df := flag_tests d
  have hf := df.1.geometry
  have ab : Abelian (FlagPlane Q e f) (east p) (north p) := dilation_order hf.spine hf.anchor df.2
  have m₀ := twin_mobile df (flag_twin d)
  let B' := RowQuadrance R (east p) (north p) (center p)
  have gf : RowGraph R (east p) (north p) (center p) B' := .inl fun _ _ _ => Iff.rfl
  have fill := (inhabited_iff_filled d g).mp inh
  obtain ⟨cov,one⟩ := contact_cover hf gf ab m₀ fill ((lift_columns d g gf).mpr c)
  exact (basis_all m₀).mp ⟨cov,(sight_settled m₀ cov).mpr ⟨fill,one⟩⟩

theorem paired_three (d : DualTests Q e f o) (g : RowGraph Q e f o A)
    (c : Columns Q e f A) (inh : InhabitedReadings Q e f A) :
    let p := d.1.geometry.spine
    ∃ j, Three (FlagPlane Q e f) (east p) (north p) j := by
  obtain ⟨⟨j,gen⟩,all⟩ := paired_intrinsic d g c inh
  exact ⟨j,(all j gen).inputs⟩

theorem paired_three_iff (d : DualTests Q e f o) (g : RowGraph Q e f o A) :
    let p := d.1.geometry.spine
    Columns Q e f A ∧ InhabitedReadings Q e f A ↔
      ∃ j, Three (FlagPlane Q e f) (east p) (north p) j := by
  intro p
  refine ⟨fun ⟨c,inh⟩ => paired_three d g c inh,?_⟩
  rintro ⟨j,hj⟩
  have b := Basis.intrinsic_iff.mpr hj
  have df := flag_tests d
  have hf := df.1.geometry
  have ab : Abelian (FlagPlane Q e f) (east p) (north p) := dilation_order hf.spine hf.anchor df.2
  have m₀ := on_turn (twin_mobile df (flag_twin d)) b.turning
  let R := FlagPlane Q e f
  let B' := RowQuadrance R (east p) (north p) (center p)
  have gf : RowGraph R (east p) (north p) (center p) B' := .inl fun _ _ _ => Iff.rfl
  have cov := (cover_iff m₀ b.turning).mpr b.cover
  have set := (settled_iff m₀ b.turning).mpr b.limits
  exact ⟨(lift_columns d g gf).mp (cover_contacts hf gf ab m₀ cov set),
    (inhabited_iff_filled d g).mpr (settled_filled m₀ set)⟩

#print axioms InhabitedReadings
#print axioms inhabited_iff_filled
#print axioms paired_intrinsic
#print axioms paired_three
#print axioms paired_three_iff
end Fibres
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

