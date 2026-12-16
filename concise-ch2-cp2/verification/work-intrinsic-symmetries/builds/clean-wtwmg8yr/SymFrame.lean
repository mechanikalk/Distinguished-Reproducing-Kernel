import SymFix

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

/- Recover the two coordinates as pairings with the marked axes.
   The bridge may be multivalued away from the first axis. -/
theorem frame_pairings (p : Spine Q e f o) (g : Grid Q e f a b x) :
    Projective.pairing Q e x e a ∧ Projective.pairing Q e x f b := by
  have ops := Seed.moves p.incidence p.moves
  exact ⟨pair_grid p g (p.row_zero (.inl rfl)) (adjoint_unit p) (adjoint_zero p)
      (p.unit_right g.1) (p.times_zero_right g.2.1) (ops.plus_zero g.1 p.origin),
    pair_grid p g (p.incidence.mark p.origin) (adjoint_zero p) (adjoint_unit p)
      (p.times_zero_right g.1) (p.unit_right g.2.1)
      (ops.commute p.origin (ops.plus_zero g.2.1 p.origin))⟩

theorem frame_coordinates (p : Spine Q e f o) (d : Bridge Q Q D)
    (de : D e e) (df : D f f) (dx : D x y)
    (gx : Grid Q e f a b x) (gy : Grid Q e f u v y) : D a u ∧ D b v := by
  obtain ⟨_,da⟩ := d.left a
  obtain ⟨_,db⟩ := d.left b
  obtain ⟨xe,xf⟩ := frame_pairings p gx
  obtain ⟨ye,yf⟩ := frame_pairings p gy
  exact ⟨pair_unique p ((carry_pairing p p d de dx de da).mp xe) ye ▸ da,
    pair_unique p ((carry_pairing p p d de dx df db).mp xf) yf ▸ db⟩

theorem frame_fixed (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (s : AxisTest F e o) (d : Bridge (Links (Entries F)) (Links (Entries F)) D)
    (de : D e e) (df : D f f) (g : Generator (Links (Entries F)) e i) (di : D i i) :
    ∀ x y, D x y → SameRow (Links (Entries F)) x y := by
  intro x y dx
  have p := r.spine
  obtain ⟨_,_,gx⟩ := p.cover x
  obtain ⟨_,_,gy⟩ := p.cover y
  obtain ⟨da,db⟩ := frame_coordinates p d de df dx gx gy
  obtain rfl := fixed_axis F r s d de g di gx.1 da
  obtain rfl := fixed_axis F r s d de g di gx.2.1 db
  exact p.labels gx gy

/- Composing with the coordinatewise adjoint fixes the phase.
   The identity conclusion on rows recovers the adjoint relation on
   the original representatives, with no choice of a twin function. -/
theorem frame_twin (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (s : AxisTest F e o) (d : Bridge (Links (Entries F)) (Links (Entries F)) D)
    (de : D e e) (df : D f f) (g : Generator (Links (Entries F)) e i)
    (ij : Adjoint (Links (Entries F)) e f i j) (di : D i j) :
    ∀ x y, D x y → Twin (Links (Entries F)) e f x y := by
  have p := r.spine
  have tests := r.source.diagonal.tests
  have m : Abelian (Links (Entries F)) e f :=
    fun {_ _ _} h => dilation_order p tests.1.geometry.anchor tests.2 h
  have mirror := twin_bridge p ((commute_abelian p).mpr m)
  have tf : Twin (Links (Entries F)) e f f f :=
    ⟨_,_,_,_,p.incidence.mark p.origin,p.incidence.mark p.origin,adjoint_zero p,adjoint_unit p⟩
  have rows := frame_fixed F r s (bridge_chain d mirror)
    ⟨e,de,adjoint_motion p (adjoint_unit p)⟩ ⟨f,df,tf⟩ g
    ⟨j,di,adjoint_motion p (ij.reverse p)⟩
  intro x y dx
  obtain ⟨z,yz⟩ := mirror.left y
  have xz := rows x z ⟨y,dx,yz⟩
  exact (ReflectionTest.twin_replace p yz (fun a => (xz a).symm)).reverse p

/- Distinct output representatives of the phase are impossible even
   for a multivalued bridge. The two tests distinguish the induced
   actions without any global equality principle on points. -/
theorem frame_actions (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (s : AxisTest F e o) (d : Bridge (Links (Entries F)) (Links (Entries F)) D)
    (de : D e e) (df : D f f) (g : Generator (Links (Entries F)) e i)
    (ij : Adjoint (Links (Entries F)) e f i j) :
    (D i i ∨ D i j) ∧ ¬ (D i i ∧ D i j) ∧
    (D i i ↔ ∀ x y, D x y → SameRow (Links (Entries F)) x y) ∧
    (D i j ↔ ∀ x y, D x y → Twin (Links (Entries F)) e f x y) := by
  have p := r.spine
  have tests := r.source.diagonal.tests
  have anc := tests.1.geometry.anchor
  have m : Abelian (Links (Entries F)) e f :=
    fun {_ _ _} h => dilation_order p anc tests.2 h
  have phase := generator_phase p anc m g
  obtain ⟨_,ne,add,pair⟩ := phase_pair p anc m phase
  obtain ⟨_,ai,_,z⟩ := phase
  obtain rfl := adjoint_unique p ai ij
  obtain rfl := (Seed.moves p.incidence p.moves).cancel p.origin add z
  obtain ⟨u,du⟩ := d.left i
  have gu : Generator (Links (Entries F)) e u := by
    obtain ⟨a,h,ia⟩ := (generator_edge tests).mp g
    obtain ⟨_,da⟩ := d.left a
    exact (generator_edge tests).mpr
      ⟨_,(carry_star p p d de du da).mp h,(d.edge du da).mp ia⟩
  refine ⟨?_,fun h => ne (p.axis ai.1 (d.same_row h.1 h.2)),
    ⟨frame_fixed F r s d de df g,?_⟩,⟨frame_twin F r s d de df g ai,?_⟩⟩
  · rcases (pair u).mp ((phase_image_iff p anc).mpr (generator_phase p anc m gu)) with eq|eq
    · exact .inl (eq ▸ du)
    exact .inr (eq ▸ du)
  · intro h
    exact p.axis ai.radial (fun t => (h _ _ du t).symm) ▸ du
  intro h
  exact adjoint_unique p ((h _ _ du).axis p ai.radial) ai ▸ du

#print axioms frame_pairings
#print axioms frame_coordinates
#print axioms frame_fixed
#print axioms frame_twin
#print axioms frame_actions
end SymmetryTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
