import RadialGrowthEntry


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {Y : Type} {R : Y → Y → Prop} {G : X → Y → Prop} {A : Y} {T : X → X → Prop}

/-- Parallel motions respect identical incidence rows even when names repeat. -/
theorem dc_parallel_row (sym : ∀ x y, Q x y → Q y x) (m : Generation.Parallel Q T)
    (ab : T x y) (cd : T z w) (h : SameRow Q x z) : SameRow Q y w := by
  intro k
  have test (nk : ¬ Origin Q k) : Q y k ↔ Q w k :=
    ((m.compare nk ab cd).mp (fun t _ => h t)) k (.inl rfl)
  exact ⟨fun g => (test (fun b => b y (sym _ _ g))).mp g,
    fun g => (test (fun b => b w (sym _ _ g))).mpr g⟩

/-- A turn still squares to the original row when the two steps use different
representatives of their common intermediate point. -/
theorem dc_push_turn (d : Bridge Q R G) (sym : ∀ x y, Q x y → Q y x) (m : Turn Q T) :
    Turn R (ir_push G T) := by
  obtain ⟨p,⟨o,ho,oo⟩,sq,no⟩ := m
  obtain ⟨u,du⟩ := d.left o
  refine ⟨ir_parallel d p,⟨u,(d.origin du).mp ho,o,o,du,du,oo⟩,?_,?_⟩
  · rintro a b c ⟨x,y,dx,dy,xy⟩ ⟨v,z,dv,dz,vz⟩
    obtain ⟨w,yw⟩ := p.total y
    apply (ir_push_row d dx dz).mp
    have row := dc_parallel_row sym p yw vz (d.flip.same_row dy dv)
    exact fun t => (sq x y w xy yw t).trans (row t)
  intro all
  apply no
  intro x y xy
  obtain ⟨a,dx⟩ := d.left x
  obtain ⟨b,dy⟩ := d.left y
  exact (ir_push_row d dx dy).mpr (all a b ⟨x,y,dx,dy,xy⟩)

theorem dc_push_contact (d : Bridge Q R G) (sym : ∀ x y, Q x y → Q y x) (dx : G x A)
    (c : ContactUnit Q x) : ContactUnit R A := by
  obtain ⟨T,y,m,xy,e⟩ := c
  obtain ⟨B,dy⟩ := d.left y
  exact ⟨_,B,dc_push_turn d sym m,⟨x,y,dx,dy,xy⟩,(d.edge dx dy).mp e⟩

theorem dc_contact_map (d : Bridge Q R G) (sym : ∀ x y, Q x y → Q y x) (dx : G x A) :
    ContactUnit Q x ↔ ContactUnit R A :=
  ⟨dc_push_contact d sym dx,dc_push_contact d.flip (ir_push_sym d sym) dx⟩

theorem dc_interior_map (d : Bridge Q R G) (sym : ∀ x y, Q x y → Q y x) (dx : G x A) :
    UnitInterior Q x ↔ UnitInterior R A :=
  ir_carry_exists d fun dy => and_congr (dc_contact_map d sym dy)
    (and_congr (not_congr (ir_push_row d dx dy)) (or_congr (d.origin dx) (ir_same d dx dx dy)))

#print axioms dc_parallel_row
#print axioms dc_push_turn
#print axioms dc_push_contact
#print axioms dc_contact_map
#print axioms dc_interior_map
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
