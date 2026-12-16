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

/- Before a representative of conjugation is available the scalar
   identities already assemble any two recurrent self-readings. -/
theorem see_pair (h : FactorGeometry Q e f o) (ab : Abelian Q e f)
    (g : RowGraph Q e f o A) (ai : Adjoint Q e f i j) (ij : Times Q e f i j e)
    (sum : Plus Q e f i j o) (ra : Readings.Reading A a a) (rb : Readings.Reading A b b)
    (u : Readings.Recurs Q e A U a) (v : Readings.Recurs Q e A (Readings.Spin Q e j U) b) :
    ∃ x, Readings.Observed Q e A U x := by
  have p := h.spine
  have ax := (reading_self_iff h g).mp ra
  have bx := (reading_self_iff h g).mp rb
  obtain ⟨_,ib⟩ := p.product ai.radial bx.1
  obtain ⟨x,add⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin ax.1 (product_axis ib)
  obtain ⟨y,xj⟩ := p.product add.1 ai.1
  have xy : Cartesian Q e f i x a b := ⟨ax,bx,_,ib,add⟩
  obtain ⟨l,r⟩ := (Cartesian.components p ab ai ij sum xj).mp xy
  exact ⟨x,j,y,a,b,phase_generator p h.anchor (phase_reverse p ai ij sum),
    (p.incidence.projective_times p.moves _ _ _).mpr xj,
    (reading_iff h g).mpr l,u,(reading_iff h g).mpr r,v⟩

theorem seen_axis (h : FactorGeometry Q e f o) (g : RowGraph Q e f o A)
    (v : Readings.Observed Q e A U x) : Radial Q e x := by
  obtain ⟨_,_,_,_,_,_,r,_⟩ := v
  obtain ⟨_,_,ax,_⟩ := (reading_iff h g).mp r
  exact ax.radial

/- An incidence column veto determines a unique point as soon as
   there is one observation. No endpoint or convergence rule is used. -/
theorem column_only (h : FactorGeometry Q e f o) (g : RowGraph Q e f o A)
    (rx : Radial Q e x) (yx : Q y x)
    (veto : ∀ w, ¬ Q y w → ¬ Readings.Observed Q e A U w)
    (seen : Readings.Observed Q e A U z) : z=x := by
  have p := h.spine
  have rz := seen_axis h g seen
  rcases axis_split p rz rx with eq|ne
  · exact eq
  have nz : ¬ Origin Q z := fun oz =>
    veto z (fun yz => oz _ (p.symmetric yz)) seen
  have no := ((p.pencil rz nz x).mpr rx).resolve_left ne
  exact (veto z (fun yz => no ⟨y,p.symmetric yz,p.symmetric yx⟩) seen).elim

#print axioms see_pair
#print axioms seen_axis
#print axioms column_only
end ContactsTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
