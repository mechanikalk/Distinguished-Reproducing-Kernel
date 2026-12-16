import ReflectPrune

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

namespace ReflectionTest
open Marks
open Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)


/- The second frame mark has disappeared. Only the unit, incidence,
   and the projective adjoint of each emitted axial value are used. -/
def AxisRun (Q : X → X → Prop) (e : X) (U : X → X → Prop) :=
  (∃ i, Generator Q e i ∧ Flow.Printed Q e i U) ∧ Flow.FastGraph Q e U ∧
  ∃ (Z : Type) (init : Z) (next : Z → Z) (emit mate : Z → X),
    (∀ z, Projective.star Q e (emit z) (mate z)) ∧
    ∀ n, Mark Q e n → ∀ x, U n x ↔
      ∃ z, Projective.RecGraph Q e init (fun _ a b => next a=b) n z ∧ emit z=x

theorem axis_run (d : DualTests Q e f o) : AxisRun Q e U ↔ PairedRun Q e f U := by
  have h := d.1.geometry
  have p := h.spine
  constructor
  · rintro ⟨⟨j,gj,pr⟩,fast,Z,init,next,emit,mate,t,v⟩
    have pair (z : Z) : Twin Q e f (emit z) (mate z) :=
      adjoint_motion p ((conjugate_iff p h.anchor).mp ((projective_star_iff p).mp (t z)))
    exact ⟨j,gj,pr,fast,Z,init,next,fun z => ⟨emit z,mate z,pair z⟩,v⟩
  rintro ⟨j,gj,pr,fast,Z,init,next,emit,v⟩
  have more (k : X) (mk : Mark Q e k) : ∃ l, Projective.plus Q e k e l := by
    obtain ⟨l,add⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin mk.radial
      (show Radial Q e e from .inl rfl)
    exact ⟨l,(p.incidence.projective_plus p.moves _ _ _).mpr add⟩
  obtain ⟨Y,z,step,π,onto,index⟩ := prune init next p.origin more
  obtain ⟨_,a,_⟩ := generator_phase p h.anchor (dilation_order p h.anchor d.2) gj
  refine ⟨⟨j,gj,pr⟩,fast,Y,z,step,fun y => (emit (π y)).point,fun y => (emit (π y)).partner,?_,?_⟩
  · intro y
    obtain ⟨k,path⟩ := onto y
    have u := (v k path.mark _).mpr ⟨π y,path,rfl⟩
    have ax := printed_radial p a.radial pr u
    exact (projective_star_iff p).mpr
      (adjoint_conjugate p h.anchor ((emit (π y)).matchPoint.axis p ax))
  intro n mn x
  apply (v n mn x).trans
  constructor
  · rintro ⟨u,path,eq⟩
    obtain ⟨y,t,rfl⟩ := (index n u).mp path
    exact ⟨y,t,eq⟩
  rintro ⟨y,t,eq⟩
  exact ⟨π y,(index n _).mpr ⟨y,t,rfl⟩,eq⟩

theorem switch_axis {b k : X} (d : DualTests Q e f o) (d' : DualTests Q e b k) :
    PairedRun Q e f U ↔ PairedRun Q e b U :=
  (axis_run d).symm.trans (axis_run d')

def Balance (Q : X → X → Prop) (e : X) :=
  (∀ U, AxisRun Q e U → ∃ y, Marks.Tracks Q e U y ∧ ∀ z, Marks.Tracks Q e U z → z=y) ∧
  ∀ x y, Radial Q e x → Radial Q e y → Q x y →
    ∃ U, AxisRun Q e U ∧ (Marks.Tracks Q e U x ∨ Marks.Tracks Q e U y)

theorem balance_iff (d : DualTests Q e f o) :
    Balance Q e ↔ Matching Q e f := by
  constructor
  · rintro ⟨all,edges⟩
    refine ⟨fun U s => all U ((axis_run d).mpr s),?_⟩
    intro x y rx ry edge
    obtain ⟨U,a,t⟩ := edges x y rx ry edge
    exact ⟨U,(axis_run d).mp a,t⟩
  rintro ⟨all,edges⟩
  refine ⟨fun U s => all U ((axis_run d).mp s),?_⟩
  intro x y rx ry edge
  obtain ⟨U,a,t⟩ := edges x y rx ry edge
  exact ⟨U,(axis_run d).mpr a,t⟩

#print axioms AxisRun
#print axioms axis_run
#print axioms switch_axis
#print axioms Balance
#print axioms balance_iff
end ReflectionTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
