import FibreUnit
import FibreThree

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

/- Each trace must really run. The pairing is chosen only along that
   run. The stationary unit alone has a uniqueness requirement. -/
def PairedRun (Q : X → X → Prop) (e f : X) (U : X → X → Prop) :=
  ∃ i, Generator Q e i ∧ Printed Q e i U ∧ FastGraph Q e U ∧ PairedLive Q e f U

def Meets (Q : X → X → Prop) (e f : X) :=
  (∀ U, PairedRun Q e f U → ∃ x, Intersects Q e U x) ∧
  (∀ x y, Radial Q e x → Radial Q e y → Q x y →
    (∃ U, PairedRun Q e f U ∧ Intersects Q e U x) ∨
    (∃ U, PairedRun Q e f U ∧ Intersects Q e U y)) ∧
  ∀ z, Intersects Q e (Basis.Still Q e e) z → z=e

theorem run_lift (d : DualTests Q e f o) (run : PairedRun Q e f U) :
    let p := d.1.geometry.spine
    let V := Pull U (Flag.point (Q:=Q) (e:=e) (f:=f))
    Source (FlagPlane Q e f) (east p) V ∧
    ∀ z : Flag Q e f, Intersects (FlagPlane Q e f) (east p) V z ↔ Intersects Q e U z.point := by
  intro p V
  obtain ⟨i,gi,pr,sp,live⟩ := run
  have a := d.1.geometry.anchor
  have lft := flag_lift p
  obtain ⟨j,rfl⟩ := lft.onto i
  obtain ⟨_,ai,_⟩ := generator_phase p a (dilation_order p a d.2) gi
  have ax := fun n x (_ : Mark Q e n) (v : U n x) => printed_radial p ai.radial pr v
  have uv : ∀ n x : Flag Q e f, V n x ↔ U n.point x.point := fun _ _ => Iff.rfl
  exact ⟨⟨⟨j,(flag_generator_iff d (flag_tests d) j).mpr gi,
    lift_printed lft p (ae:=east p) (ai:=j) rfl ai.radial pr⟩,
    (lift_fast_iff lft p (ae:=east p) rfl uv).mpr sp,(lift_paired_iff p uv ax).mpr live⟩,
    lift_intersects_iff lft p (ae:=east p) rfl uv ax⟩

theorem run_down (d : DualTests Q e f o) {V : Flag Q e f → Flag Q e f → Prop}
    (src : Source (FlagPlane Q e f) (east d.1.geometry.spine) V) :
    let p := d.1.geometry.spine
    ∃ U, PairedRun Q e f U ∧
      ∀ z : Flag Q e f, Intersects (FlagPlane Q e f) (east p) V z ↔ Intersects Q e U z.point := by
  intro p
  obtain ⟨⟨j,gj,pr⟩,speed,live⟩ := src
  have gi := (flag_generator_iff d (flag_tests d) j).mp gj
  have a := d.1.geometry.anchor
  have lft := flag_lift p
  obtain ⟨_,ai,_⟩ := generator_phase p a (dilation_order p a d.2) gi
  obtain ⟨U,pr',uv⟩ := descend_printed lft p (ae:=east p) (ai:=j) rfl ai.radial pr
  have ax := fun n x (_ : Mark Q e n) (v : U n x) => printed_radial p ai.radial pr' v
  exact ⟨U,⟨_,gi,pr',(lift_fast_iff lft p (ae:=east p) rfl uv).mp speed,
      (lift_paired_iff p uv ax).mp live⟩,lift_intersects_iff lft p (ae:=east p) rfl uv ax⟩

theorem run_hit (d : DualTests Q e f o) (z : Flag Q e f) :
    (∃ U, PairedRun Q e f U ∧ Intersects Q e U z.point) ↔
    Continuity.Realized (FlagPlane Q e f) (east d.1.geometry.spine) z := by
  constructor
  · rintro ⟨U,run,h⟩
    obtain ⟨src,eq⟩ := run_lift d run
    exact ⟨_,src,(eq z).mpr h⟩
  rintro ⟨V,src,h⟩
  obtain ⟨U,run,eq⟩ := run_down d src
  exact ⟨_,run,(eq z).mp h⟩

theorem meets_cover (d : DualTests Q e f o) :
    (∀ x y, Radial Q e x → Radial Q e y → Q x y →
      (∃ U, PairedRun Q e f U ∧ Intersects Q e U x) ∨
      (∃ U, PairedRun Q e f U ∧ Intersects Q e U y)) ↔
    Continuity.Cover (FlagPlane Q e f) (east d.1.geometry.spine) := by
  have p := d.1.geometry.spine
  have lft := flag_lift p
  have ax := lft.radial_iff (k:=east p) (.inl rfl)
  constructor
  · intro h u v ru rv edge
    exact (h u.point v.point ((ax u).mp ru) ((ax v).mp rv) edge).imp
      (run_hit d u).mp (run_hit d v).mp
  intro h x y rx ry edge
  obtain ⟨u,rfl⟩ := lft.onto x
  obtain ⟨v,rfl⟩ := lft.onto y
  exact (h u v ((ax u).mpr rx) ((ax v).mpr ry) edge).imp (run_hit d u).mpr (run_hit d v).mpr

theorem meets_filled (d : DualTests Q e f o) :
    (∀ U, PairedRun Q e f U → ∃ x, Intersects Q e U x) ↔
    Filled (FlagPlane Q e f) (east d.1.geometry.spine) := by
  have onto := (flag_lift d.1.geometry.spine).onto
  constructor
  · intro h V src
    obtain ⟨U,run,eq⟩ := run_down d src
    obtain ⟨x,hx⟩ := h U run
    obtain ⟨z,rfl⟩ := onto x
    exact ⟨z,(eq z).mpr hx⟩
  intro fill U run
  obtain ⟨src,eq⟩ := run_lift d run
  obtain ⟨z,hz⟩ := fill _ src
  exact ⟨z.point,(eq z).mp hz⟩

#print axioms PairedRun
#print axioms Meets
#print axioms meets_filled
#print axioms run_lift
#print axioms run_down
#print axioms run_hit
#print axioms meets_cover
end Fibres
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
