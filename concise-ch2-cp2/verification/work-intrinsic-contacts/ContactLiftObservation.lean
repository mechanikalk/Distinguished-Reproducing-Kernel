import ContactLiftFast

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

namespace ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

variable {B : Flag Q e f → Flag Q e f → Flag Q e f → Prop} {V : Flag Q e f → Flag Q e f → Prop}
variable (d : DualTests Q e f o)
variable (df : DualTests (FlagPlane Q e f) (east d.1.geometry.spine) (north d.1.geometry.spine)
  (center d.1.geometry.spine))
include d df

theorem flag_generator_iff (z : Flag Q e f) :
    Generator (FlagPlane Q e f) (east d.1.geometry.spine) z ↔ Generator Q e z.point := by
  have h := d.1.geometry
  have hf := df.1.geometry
  have p := h.spine
  have phase := lift_phase_iff (flag_lift p) p (ae:=east p) (af:=north p) (ao:=center p) rfl rfl z
  exact ⟨fun gz => phase_generator p h.anchor (phase.mp
    (generator_phase hf.spine hf.anchor (dilation_order hf.spine hf.anchor df.2) gz)),
    fun gz => phase_generator hf.spine hf.anchor (phase.mpr
      (generator_phase p h.anchor (dilation_order p h.anchor d.2) gz))⟩

variable (g : RowGraph Q e f o A)
variable (gf : RowGraph (FlagPlane Q e f) (east d.1.geometry.spine) (north d.1.geometry.spine)
  (center d.1.geometry.spine) B)
include g gf

theorem flag_reading_iff (x a : Flag Q e f) :
    Readings.Reading B x a ↔ Readings.Reading A x.point a.point := by
  have p := d.1.geometry.spine
  exact (reading_iff df.1.geometry gf).trans
    ((lift_half_iff (flag_lift p) p (ae:=east p) (af:=north p) rfl rfl x a).trans
      (reading_iff d.1.geometry g).symm)

/- The sample reading supplies exactly the radiality required for the
   equality branch of the ball. The proposed recurrent value is arbitrary. -/
theorem flag_recurs_iff (uv : ∀ n x : Flag Q e f, V n x ↔ U n.point x.point) (z : Flag Q e f) :
    Readings.Recurs (FlagPlane Q e f) (east d.1.geometry.spine) B V z ↔
      Readings.Recurs Q e A U z.point := by
  have p := d.1.geometry.spine
  have lft := flag_lift p
  have pos := lift_positive_iff lft p (ae:=east p) rfl
  have mark := lift_mark_iff lft p (ae:=east p) rfl
  have late := lift_later_iff lft p (ae:=east p) rfl
  refine lft.every fun t => imp_congr (pos t) (lft.every fun n => imp_congr (mark n)
    (lft.witness fun k => lft.witness fun x => lft.witness fun a =>
      and_congr (mark k) (and_congr (late n k) (and_congr (uv k x) ?_))))
  have read := flag_reading_iff d df g gf x a
  have ball (r : Readings.Reading A x.point a.point) :=
    lift_ball_iff lft p (ae:=east p) rfl a z t (((reading_iff d.1.geometry g).mp r).fixed p).1
  exact ⟨fun ⟨r,b⟩ => ⟨read.mp r,(ball (read.mp r)).mp b⟩,
    fun ⟨r,b⟩ => ⟨read.mpr r,(ball r).mpr b⟩⟩

theorem flag_observed_iff (uv : ∀ n x : Flag Q e f, V n x ↔ U n.point x.point) (z : Flag Q e f) :
    Readings.Observed (FlagPlane Q e f) (east d.1.geometry.spine) B V z ↔
      Readings.Observed Q e A U z.point := by
  have p := d.1.geometry.spine
  have lft := flag_lift p
  have mul {x y u : Flag Q e f} := lft.projective_times p
    (a:=east p) (b:=north p) (c:=center p) (x:=x) (y:=y) (z:=u) rfl rfl rfl
  have spin (j n y : Flag Q e f) :
      Readings.Spin (FlagPlane Q e f) (east p) j V n y ↔
        Readings.Spin Q e j.point U n.point y.point :=
    lft.witness fun x => and_congr (uv n x) mul
  have read := flag_reading_iff d df g gf
  exact lft.witness fun j => lft.witness fun y => lft.witness fun a => lft.witness fun b =>
    and_congr (flag_generator_iff d df j) (and_congr mul (and_congr (read z a)
      (and_congr (flag_recurs_iff d df g gf uv a) (and_congr (read y b)
        (flag_recurs_iff d df g gf (spin j) b)))))

#print axioms flag_generator_iff
#print axioms flag_reading_iff
#print axioms flag_recurs_iff
#print axioms flag_observed_iff
end ContactsTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
