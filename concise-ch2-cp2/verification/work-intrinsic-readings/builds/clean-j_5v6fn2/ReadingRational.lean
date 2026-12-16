import ReadingObservation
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
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

/- Compare a reading with every signed rational centre and positive
   tolerance. One-way preservation of these tests suffices. -/
def Determines (Q : X → X → Prop) (e a : X) :=
  ∀ b, Radial Q e b → (∀ s t, Continuity.SignedRatio Q e s → Flow.Positive Q e t →
    Flow.Ball Q e s a t → Flow.Ball Q e s b t) → b=a

theorem reading_approx (h : FactorGeometry Q e f o) (g : RowGraph Q e f o A)
    (ab : Abelian Q e f) (m₀ : Mobile Q e f i) (vis : Continuity.Realized Q e x)
    (v : Reading A x a) (pt : Flow.Positive Q e t) :
    ∃ s, Continuity.SignedRatio Q e s ∧ Flow.Ball Q e s a t := by
  obtain ⟨j,gj⟩ : ∃ j, Generator Q e j := by
    obtain ⟨_,⟨⟨j,gj,_⟩,_⟩,_⟩ := vis
    exact ⟨j,gj⟩
  have turn := (generator_iff m₀).mp gj
  have m₁ := on_turn m₀ turn
  have p := h.spine
  have phase : AxialPhase Q e f o j := generator_phase p h.anchor ab gj
  obtain ⟨z,d,⟨s,b,u,rs,rb,jb,sum⟩,add,bd⟩ :=
    norm_visit_sample m₁ turn ((Continuity.realized_iff m₀ turn).mp vis) pt
  have cart : Cartesian Q e f j z s b :=
    ⟨(conjugate_iff p h.anchor).mp (sr_fixed m₁ rs),
     (conjugate_iff p h.anchor).mp (sr_fixed m₁ rb),u,jb,sum⟩
  have zs := (reading_iff h g).mpr (cart.trace p ab phase)
  exact ⟨s,rs,reading_ball h g m₀ pt zs v (ball_reverse m₀ pt (ball_from m₀ add bd))⟩

theorem reached_determines (h : FactorGeometry Q e f o) (g : RowGraph Q e f o A)
    (ab : Abelian Q e f) (m₀ : Mobile Q e f i) (sep : Continuity.Separated Q e f)
    (vis : Continuity.Realized Q e x) (v : Reading A x a) : Determines Q e a := by
  intro b rb preserve
  have ra := (((reading_iff h g).mp v).fixed h.spine).radial
  obtain ⟨d,add⟩ := m₀.panel.moves.solve h.spine.origin ra rb
  have zero : Origin Q d := by
    apply sep
    intro t pt
    obtain ⟨r,pr,chain⟩ := close_chain m₀ ra pt
    obtain ⟨s,rs,sa⟩ := reading_approx h g ab m₀ vis v pr
    exact ball_to m₀ pt add (chain sa (preserve s r rs pr sa))
  exact m₀.panel.moves.single h.spine.origin add (m₀.panel.moves.plus_zero ra zero)

#print axioms Determines
#print axioms reading_approx
#print axioms reached_determines

end Readings
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

