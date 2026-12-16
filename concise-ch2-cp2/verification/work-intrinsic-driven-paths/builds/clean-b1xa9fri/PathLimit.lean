import ActionEntry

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

namespace Driven
open ActionFrame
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


/- At a selected mark the printed expression already has a sample.
   Neither direction needs a stream choosing one value at every mark. -/
theorem sampled_iff (h : Three Q e f i) (sw : Sweep Q e) (pr : Flow.Printed Q e i U)
    (fast : Flow.FastGraph Q e U) :
    Intersects Q e U x ↔ Flow.End Q e U x := by
  have m := mobile_of_sweep h sw
  have samples := Readings.printed_samples (Basis.basic_of_three h) pr
  constructor
  · intro hit t ht
    obtain ⟨_,pb,g⟩ := close_three m ht
    obtain ⟨j,a,mj,ra,small⟩ := radius_cofinal m pb
    obtain ⟨v,val⟩ := samples j mj
    obtain ⟨_,w,rb,vw,wx⟩ := hit j mj v val
    obtain rfl := radius_unique m mj ra rb
    refine ⟨j,mj,?_⟩
    intro k mk jk u hu
    exact g (map_sample_axis m fast mk hu)
      (small (radius_fast m fast mj ra mk mj jk (now m mj) hu val)) (small vw) (small wx)
  intro endpoint j mj y val
  obtain ⟨a,ra,pa⟩ := radius_exists m mj
  have after : Continuity.Tail Q e (Flow.Later Q e j) := ⟨j,mj,fun _ _ g => g⟩
  obtain ⟨k,mk,jk,test⟩ := take_sample m (both_tails m after (at_end endpoint pa))
  obtain ⟨v,sample⟩ := samples k mk
  exact ⟨a,v,ra,radius_fast m fast mj ra mj mk (now m mj) jk val sample,test v sample⟩

theorem sampled_one (h : Three Q e f i) (sw : Sweep Q e) (pr : Flow.Printed Q e i U)
    (fast : Flow.FastGraph Q e U) (hit : Intersects Q e U x) :
    Radial Q e x ∧ ∀ y, Intersects Q e U y → y=x := by
  have m := mobile_of_sweep h sw
  have b := Basis.basic_of_three h
  have turn : Basis.Turning Q e f i := ⟨b.panel,b.turn⟩
  have samples := Readings.printed_samples b pr
  have axis {v : X} (lim : Flow.End Q e U v) : Radial Q e v :=
    finite_axis (param_finite m turn (.inl ⟨pr,fast,lim⟩) samples)
  have hx := (sampled_iff h sw pr fast).mp hit
  refine ⟨axis hx,?_⟩
  intro y hy
  have endy := (sampled_iff h sw pr fast).mp hy
  apply endpoint_equal m ((continuity_report h).feedback sw).2.2 (axis endy) (axis hx) endy hx
  intro j mj
  obtain ⟨z,v⟩ := samples j mj
  exact ⟨z,v,v⟩

#print axioms sampled_iff
#print axioms sampled_one

end Driven
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
