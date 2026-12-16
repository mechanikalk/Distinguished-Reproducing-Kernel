import OrbitRotation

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

namespace OrbitTest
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

/- The order bit records whether both coordinates are first conjugated.
   Only the second coordinate is then multiplied by b. -/
def Acts (Q : X → X → Prop) (e f b : X) (bit : Bool) :=
  if bit then Chain (Twin Q e f) (TurnSecond Q e f b) else TurnSecond Q e f b

theorem action (r : ReturnsAt K e f o) (h : UnitFactor (Links K) e f b) (bit : Bool) :
    Corresponds (Acts (Links K) e f b bit) K K ∧ OrderBit K (Acts (Links K) e f b bit) bit := by
  obtain ⟨g,t⟩ := rotation r h
  cases bit
  · exact ⟨g,t⟩
  obtain ⟨m,c⟩ := mirror_graph r
  exact ⟨m.chain g,Crosses.before c t⟩

theorem action_mark (p : Spine Q e f o) (h : UnitFactor Q e f b) (bit : Bool) :
    Acts Q e f b bit f y ↔ Grid Q e f o b y := by
  cases bit
  · exact rotation_mark p h
  have gf := p.incidence.mark p.origin
  have tf : Twin Q e f f f := ⟨_,_,_,_,gf,gf,adjoint_zero p,adjoint_unit p⟩
  refine ⟨?_,fun gy => ⟨f,tf,(rotation_mark p h).mpr gy⟩⟩
  rintro ⟨_,tx,_,_,_,gx,m,gy⟩
  obtain ⟨rfl,rfl⟩ := p.incidence.coords p.moves gf gx (tf.same p tx)
  exact p.incidence.rays.single m (p.unit_left h.radial) ▸ gy

theorem action_sub (r : ReturnsAt K e f o) {bit : Bool} (d : Covers D)
    (h : UnitFactor (Links K) e f b) (sub : ∀ x y, D x y → Acts (Links K) e f b bit x y) :
    Corresponds D K K ∧ OrderBit K D bit := by
  obtain ⟨g,t⟩ := action r h bit
  refine ⟨⟨d,fun dx dy dz => g.2 (sub _ _ dx) (sub _ _ dy) (sub _ _ dz)⟩,?_⟩
  cases bit
  · have m : Transport K (Acts (Links K) e f b false) := t
    exact ⟨d.1,d.2,fun dx dy => m.2.2 (sub _ _ dx) (sub _ _ dy)⟩
  have m : Crosses K (Acts (Links K) e f b true) := t
  exact ⟨d.1,d.2,fun dx dy => m.2.2 (sub _ _ dx) (sub _ _ dy)⟩

/- Undo the reversal, when present, by precomposing with the twin.
   Even when the intermediate point has several representatives, each
   one witnesses containment in the same action. -/
theorem action_factor (r : ReturnsAt K e f o) {bit : Bool} (g : Corresponds D K K)
    (v : OrderBit K D bit) :
    ∃ b, UnitFactor (Links K) e f b ∧ ∀ x y, D x y → Acts (Links K) e f b bit x y := by
  cases bit
  · exact ((rotation_iff r).mp ⟨g,v⟩).2
  obtain ⟨m,c⟩ := mirror_graph r
  obtain ⟨b,h,sub⟩ := ((rotation_iff r).mp ⟨m.chain g,Crosses.chain c v⟩).2
  refine ⟨b,h,?_⟩
  intro x y dx
  obtain ⟨z,tx⟩ := twin_total r.spine x
  exact ⟨z,tx,sub z y ⟨x,tx.reverse r.spine,dx⟩⟩

theorem action_iff (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (rows : PreservesRows F e o) :
    Corresponds D (Entries F) (Entries F) ↔ Covers D ∧
      ∃ b bit, UnitFactor (Links (Entries F)) e f b ∧
        ∀ x y, D x y → Acts (Links (Entries F)) e f b bit x y := by
  constructor
  · intro g
    obtain ⟨bit,v,_⟩ := unique_bit F r ((axis_iff F r).mp rows) g
    obtain ⟨b,h,sub⟩ := action_factor r g v
    exact ⟨g.1,b,bit,h,sub⟩
  rintro ⟨d,_,_,h,sub⟩
  exact (action_sub r d h sub).1

theorem action_unique (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (rows : PreservesRows F e o) {i j : Bool} (d : Covers D)
    (hb : UnitFactor (Links (Entries F)) e f b) (hc : UnitFactor (Links (Entries F)) e f c)
    (db : ∀ x y, D x y → Acts (Links (Entries F)) e f b i x y)
    (dc : ∀ x y, D x y → Acts (Links (Entries F)) e f c j x y) : b=c ∧ i=j := by
  have p := r.spine
  obtain ⟨y,dy⟩ := d.1 f
  have gb := (action_mark p hb i).mp (db f y dy)
  have gc := (action_mark p hc j).mp (dc f y dy)
  obtain ⟨g,vi⟩ := action_sub r d hb db
  obtain ⟨_,_,only⟩ := unique_bit F r ((axis_iff F r).mp rows) g
  exact ⟨(p.incidence.coords p.moves gb gc (fun _ => Iff.rfl)).2,
    (only i vi).trans (only j (action_sub r d hc dc).2).symm⟩

#print axioms Acts
#print axioms action
#print axioms action_mark
#print axioms action_sub
#print axioms action_factor
#print axioms action_iff
#print axioms action_unique
end OrbitTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
