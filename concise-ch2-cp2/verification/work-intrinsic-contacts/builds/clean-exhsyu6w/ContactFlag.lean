import ReadingEntry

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
variable {B : X → X → X} {d g k s : X}

namespace ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

/- The anchor gives an incident pair on the marked ray. Either compatible
   endpoint comes with a printed source and hence a generator. -/
theorem contact_generator (h : FactorGeometry Q e f o) (c : Readings.Contacts Q e A) :
    ∃ i, Generator Q e i := by
  obtain ⟨_,v,_,rv,_,ve⟩ := h.anchor
  have from_column {x} (col : Readings.Compatible Q e A x) : ∃ i, Generator Q e i := by
    obtain ⟨_,src,_⟩ := col
    obtain ⟨i,gi,_⟩ := src.1
    exact ⟨i,gi⟩
  exact (c v e rv (.inl rfl) ve).elim from_column from_column

theorem flag_tests (d : DualTests Q e f o) :
    DualTests (FlagPlane Q e f) (east d.1.geometry.spine) (north d.1.geometry.spine)
      (center d.1.geometry.spine) := by
  have h := d.1.geometry
  have p := h.spine
  have fp := flag_spine p
  have anc := fp.step_iff.mp (flag_step p h.anchor)
  have ab : Abelian Q e f := dilation_order p h.anchor d.2
  have planar := (flag_drawing p h.anchor ab).plane
  exact ⟨plane_tests (spine_geometry fp anc),(dilation_abelian fp anc).mpr
    (abelian_of_planar planar)⟩

theorem flag_twin (d : DualTests Q e f o) :
    TwinRepresentative (FlagPlane Q e f) (east d.1.geometry.spine) (north d.1.geometry.spine) := by
  have h := d.1.geometry
  have p := h.spine
  have fp := flag_spine p
  exact contact_to_twin fp (fp.step_iff.mp (flag_step p h.anchor))
    (flag_contact p h.anchor (dilation_order p h.anchor d.2))

/- On flags the motion actually exchanges the two representatives.
   It squares to the identity at every flag and moves each generator. -/
theorem flag_involution (d : DualTests Q e f o) :
    let p := d.1.geometry.spine
    ∃ r : NativeIncidenceDiagram.Relabel (FlagPlane Q e f) (FlagPlane Q e f),
      r.send (east p)=east p ∧ r.send (north p)=north p ∧
      (∀ x, r.send (r.send x)=x) ∧
      ∀ i, Generator (FlagPlane Q e f) (east p) i → r.send i≠i := by
  intro p
  have h := (flag_tests d).1.geometry
  have ab : Abelian Q e f := dilation_order p d.1.geometry.anchor d.2
  have fab : Abelian (FlagPlane Q e f) (east p) (north p) :=
    dilation_order h.spine h.anchor (flag_tests d).2
  refine ⟨mirrorMap p ab,rfl,rfl,fun _ => rfl,?_⟩
  intro i gi eq
  obtain ⟨_,ai,ij,sum⟩ := generator_phase h.spine h.anchor fab gi
  have same := adjoint_unique h.spine (flag_adjoint p i ai.radial) ai
  exact phase_distinct h.spine h.anchor ai ij sum (eq.symm.trans same)

theorem flag_motion (d : DualTests Q e f o)
    (A : Flag Q e f → Flag Q e f → Flag Q e f → Prop)
    (c : Readings.Contacts (FlagPlane Q e f) (east d.1.geometry.spine) A) :
    Readings.MovesFrame (FlagPlane Q e f) (east d.1.geometry.spine) (north d.1.geometry.spine) := by
  obtain ⟨i,gi⟩ := contact_generator (flag_tests d).1.geometry c
  obtain ⟨r,re,rf,_,move⟩ := flag_involution d
  exact ⟨r,re,rf,i,move i gi⟩

#print axioms contact_generator
#print axioms flag_tests
#print axioms flag_twin
#print axioms flag_involution
#print axioms flag_motion
end ContactsTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
