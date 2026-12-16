import ReadingProjection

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

/- Look at the same real measurement in two positions. The observations
   need not recur together. The turn j is itself a displacement recovered
   from incidence. No orientation is selected in this definition. -/
def Observed (Q : X → X → Prop) (e : X) (A : X → X → X → Prop) (U : X → X → Prop) (x : X) :=
  ∃ j y a b, Generator Q e j ∧ Projective.times Q e x j y ∧
    Reading A x a ∧ Recurs Q e A U a ∧ Reading A y b ∧ Recurs Q e A (Spin Q e j U) b

theorem observed_end (h : FactorGeometry Q e f o) (g : RowGraph Q e f o A)
    (ab : Abelian Q e f) (m₀ : Mobile Q e f i) (speed : FastGraph Q e U)
    (see : Observed Q e A U x) : End Q e U x := by
  obtain ⟨j,y,a,b,gj,xj,ra,ha,rb,hb⟩ := see
  have p := h.spine
  obtain ⟨k,aj,ji,add⟩ := generator_phase p h.anchor ab gj
  have gi := phase_generator p h.anchor (phase_reverse p aj ji add)
  have turn := (generator_iff m₀).mp gi
  have ai := aj.reverse p
  have sum := m₀.panel.moves.commute p.origin add
  have v := (Cartesian.components p ab ai (ab ji) sum
    ((m₀.panel.times_iff _ _ _).mp xj)).mpr ⟨(reading_iff h g).mp ra,(reading_iff h g).mp rb⟩
  obtain ⟨_,ib,z⟩ := v.value
  exact assemble h g ab (on_turn m₀ turn) turn ai (ab ji) sum speed ha hb ib z

theorem observed_of_end (h : FactorGeometry Q e f o) (g : RowGraph Q e f o A)
    (ab : Abelian Q e f) (m₀ : Mobile Q e f i) (turn : Basis.Turning Q e f i)
    (speed : FastGraph Q e U) (smp : Samples Q e U)
    (rx : Radial Q e x) (lim : End Q e U x) : Observed Q e A U x := by
  have p := h.spine
  obtain ⟨j,ai,ij,add⟩ := generator_phase p h.anchor ab ((generator_iff m₀).mpr turn)
  have gj := phase_generator p h.anchor (phase_reverse p ai ij add)
  obtain ⟨y,xj⟩ := p.product rx ai.1
  obtain ⟨a,ax⟩ := trace_exists p rx
  obtain ⟨b,by'⟩ := trace_exists p (product_axis xj)
  have ra := (reading_iff h g).mpr ax
  have rb := (reading_iff h g).mpr by'
  have cj := adjoint_conjugate p h.anchor (ai.reverse p)
  have fast := spin_fast turn cj (ab ij) speed
  have all := spin_samples h m₀ ai.1 speed smp
  have rot := multiplied_end h m₀ ⟨_,cj,ij⟩ xj lim
  exact ⟨j,y,a,b,gj,(m₀.panel.times_iff _ _ _).mpr xj,ra,
    (recurrent_iff h g m₀ speed smp).mpr (project_end h g m₀ lim ra),rb,
    (recurrent_iff h g m₀ fast all).mpr (project_end h g m₀ rot rb)⟩

theorem observed_iff (h : FactorGeometry Q e f o) (g : RowGraph Q e f o A)
    (ab : Abelian Q e f) (m₀ : Mobile Q e f i) (src : Source Q e U) :
    Observed Q e A U x ↔ Intersects Q e U x := by
  obtain ⟨⟨j,gj,_⟩,speed,live⟩ := src
  apply Iff.trans _ (intersection_iff m₀ speed live).symm
  exact ⟨observed_end h g ab m₀ speed,fun lim => observed_of_end h g ab
    (on_turn m₀ ((generator_iff m₀).mp gj)) ((generator_iff m₀).mp gj) speed
    (fun _ n => map_live_term live n) (map_end_axis m₀ live speed lim) lim⟩

#print axioms Observed
#print axioms observed_end
#print axioms observed_of_end
#print axioms observed_iff
end Readings
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
