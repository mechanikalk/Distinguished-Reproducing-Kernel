import EdgeEntry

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

namespace Common
open EdgeTest
open Driven
open ActionFrame (Active Focus Branches finite_branches single active_frame local_return of_function again twin_step)
open SymReturn
open ExtensionTest
open OrbitTest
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

variable {F : X → X → X}


/- One sample at each mark suffices to pass from a common intersection
   to the limit inequalities. No sequence of choices is needed. -/
theorem script_end (m : Mobile Q e f i) (samples : Readings.Samples Q e U)
    (fast : Flow.FastGraph Q e U) (hit : Intersects Q e U x) : Flow.End Q e U x := by
  intro t ht
  obtain ⟨_,pb,g⟩ := close_three m ht
  obtain ⟨j,a,mj,ra,small⟩ := radius_cofinal m pb
  obtain ⟨v,val⟩ := samples j mj
  obtain ⟨_,w,rb,vw,wx⟩ := hit j mj v val
  obtain rfl := radius_unique m mj ra rb
  refine ⟨j,mj,?_⟩
  intro k mk jk u hu
  exact g (map_sample_axis m fast mk hu)
    (small (radius_fast m fast mj ra mk mj jk (now m mj) hu val)) (small vw) (small wx)

theorem flag_hit (d : DualTests Q e f o) (m : Mobile Q e f i)
    (sep : Continuity.Separated Q e f) (gi : Generator Q e j) (pr : Flow.Printed Q e j U)
    (fast : Flow.FastGraph Q e U) (hit : Intersects Q e U x) :
    Radial Q e x ∧ ∀ y, Intersects Q e U y → y=x := by
  have turn := (generator_iff m).mp gi
  have h := d.1.geometry
  have b : Basis.Basic Q e f j :=
    ⟨turn.panel,turn.panel.no_return (Polar.clean h.spine h.anchor),turn.turn⟩
  have samples := Readings.printed_samples b pr
  have axis {v : X} (lim : Flow.End Q e U v) : Radial Q e v :=
    finite_axis (param_finite (on_turn m turn) turn (.inl ⟨pr,fast,lim⟩) samples)
  have hx := script_end m samples fast hit
  refine ⟨axis hx,?_⟩
  intro y hy
  have ey := script_end m samples fast hy
  apply endpoint_equal m sep (axis ey) (axis hx) ey hx
  intro n mn
  obtain ⟨z,v⟩ := samples n mn
  exact ⟨z,v,v⟩

/- Reporting already gives separated endpoints on flags. The script
   itself need only supply a printed graph and a rate of approach. -/
theorem script_hit (r : ReturnsAt K e f o) (h : ActionFrame.Focus K e o)
    (s : Driven.Script (Links K) e U) (hit : Intersects (Links K) e U x) :
    Radial (Links K) e x ∧ ∀ y, Intersects (Links K) e U y → y=x := by
  have d := r.source.diagonal.tests
  have p := d.1.geometry.spine
  have l := flag_lift p
  have m := twin_mobile (flag_tests d) (flag_twin d)
  have sep := (unit_alone_iff d).mp ((germ_iff r).mp (ActionFrame.regular r h))
  obtain ⟨⟨_,gj,pr⟩,fast,eq⟩ := Driven.script_lift d s
  obtain ⟨u,rfl⟩ := l.onto x
  obtain ⟨rad,one⟩ := flag_hit (flag_tests d) m sep gj pr fast ((eq u).mpr hit)
  refine ⟨(l.radial_iff (k:=east p) (.inl rfl) u).mp rad,?_⟩
  intro y hy
  obtain ⟨v,rfl⟩ := l.onto y
  exact congrArg Flag.point (one v ((eq v).mpr hy))

#print axioms script_end
#print axioms flag_hit
#print axioms script_hit

end Common
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
