import ReadingTurn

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

namespace Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

/- Only one unrotated real measurement is tested. It uses the origin
   and unit comparisons. Rotation is constructed later on the syntax. -/
def Recurrent (Q : X → X → Prop) (e : X) (A : X → X → X → Prop) :=
  ∀ i, Generator Q e i → ∀ U, Printed Q e i U → FastGraph Q e U → ∃ a, Recurs Q e A U a

theorem recurrent_finish (h : FactorGeometry Q e f o) (g : RowGraph Q e f o A)
    (ab : Abelian Q e f) (m₀ : Mobile Q e f i) (test : Recurrent Q e A)
    (gi : Generator Q e i) (pr : Printed Q e i U) (speed : FastGraph Q e U) :
    ∃ x, End Q e U x := by
  have p := h.spine
  have turn := (generator_iff m₀).mp gi
  obtain ⟨j,ai,ij,sum⟩ := generator_phase p h.anchor ab gi
  obtain ⟨qr,rapid⟩ := spin_stream h ab m₀ turn ai ij sum pr speed
  obtain ⟨a,ha⟩ := test i gi U pr speed
  obtain ⟨b,hb⟩ := test i gi _ qr rapid
  obtain ⟨u,ib⟩ := p.product ai.radial (recurs_axis h g m₀ hb)
  obtain ⟨_,add⟩ := m₀.panel.moves.sum_exists p.origin (recurs_axis h g m₀ ha) (product_axis ib)
  exact ⟨_,assemble h g ab m₀ turn ai ij sum speed ha hb ib add⟩

theorem recurrent_filled (h : FactorGeometry Q e f o) (g : RowGraph Q e f o A)
    (ab : Abelian Q e f) (m₀ : Mobile Q e f i) (test : Recurrent Q e A) :
    Filled Q e := by
  rintro U ⟨⟨j,gj,pr⟩,fast,live⟩
  obtain ⟨x,lim⟩ := recurrent_finish h g ab (on_turn m₀ ((generator_iff m₀).mp gj))
    test gj pr fast
  exact ⟨x,intersection_of_end m₀ fast live lim⟩

theorem printed_samples (b : Basis.Basic Q e f i) (pr : Printed Q e i U) : Samples Q e U := by
  obtain ⟨Y,z,next,read,out⟩ := pr
  intro n mn
  obtain ⟨y,_,u⟩ := Seed.rec_total (init:=z) (allowed:=fun _ => True)
    (step:=fun _ a b => next a=b) True.intro (fun _ _ a _ => ⟨next a,True.intro,rfl⟩) mn
  obtain ⟨x,_,v,_⟩ := Basis.expr_value b (read y)
  exact ⟨_,(out n x).mpr ⟨_,u,v⟩⟩

theorem full_recurrent (h : FactorGeometry Q e f o) (g : RowGraph Q e f o A)
    (m₀ : Mobile Q e f i) (b : Basis.Full Q e f i) : Recurrent Q e A := by
  intro j gj U pr fast
  have written := orient_printed ((generator_iff m₀).mp gj) b.intrinsic.turning pr
  have smp := printed_samples b.intrinsic.basic written
  obtain ⟨x,p⟩ := b.limits.finish written fast
  have fx := param_finite m₀ b.intrinsic.turning (.inl ⟨written,fast,p⟩) smp
  obtain ⟨a,t⟩ := trace_exists h.spine (finite_axis fx)
  exact ⟨a,(recurrent_iff h g m₀ fast smp).mpr (project_end h g m₀ p ((reading_iff h g).mpr t))⟩

#print axioms Recurrent
#print axioms recurrent_finish
#print axioms recurrent_filled
#print axioms printed_samples
#print axioms full_recurrent
end Readings
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
