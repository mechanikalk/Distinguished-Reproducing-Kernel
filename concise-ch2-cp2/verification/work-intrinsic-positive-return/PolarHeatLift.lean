import PolarHeatGraph
import PolarLiftRule
import PolarHomControl

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.PolarLift
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast
open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open NativeIncidencePlane (Radial Grid Origin Plus Times)
open PhaseGrowth FrameBridge Rows RowsGraph EventFrame
open Probes (Entries)
open ClaudeModel.CycleForms ClaudeModel.SixPhase

variable {F : Type} [Fld F] {a b c u t w z : F} {x y : Pt F}

open SectionBalance SectionLimit Temperature
open NativeIncidencePlane (Power)
variable {X : Type} {K : X → X → X → Prop} {P : X → X → Prop} {S : X → F → Prop}
variable {e f o l m n i j k v r p : X}

/-- The midpoint exactly distinguishes a merely fixed
    square root from one with a represented sign. -/
theorem polar_heat_signs (F : Type) [Fld F] :
    (∀ w : F, Cone w → ∃ p : F, Cone p ∧ p*p=w) ↔
      StableReturn (compactPoint (F:=F)) negPoint ∧
        ∀ x : F, x†=x → Cone x ∨ Cone (-x) := by
  constructor
  · intro roots
    refine ⟨(stable_iff F).mpr ?_,?_⟩
    · intro x
      obtain ⟨p,h,sq⟩ := roots _ ⟨x,rfl⟩
      exact ⟨p,cone_fixed h,sq⟩
    intro x h
    obtain ⟨p,cp,sq⟩ := roots _ (cone_sq h)
    rcases square_cases sq with plus|minus
    · exact .inl (plus ▸ cp)
    exact .inr (minus ▸ cp)
  rintro ⟨st,signs⟩ w ⟨x,hx⟩
  obtain ⟨p,h,sq⟩ := (stable_iff F).mp st x
  rcases signs p h with plus|minus
  · exact ⟨p,plus,sq.trans hx⟩
  exact ⟨-p,minus,(show -p * -p=p*p by fring).trans (sq.trans hx)⟩

theorem polar_heat_read (law : ReturnsAt K e f o)
    (s : rows_graph_axis (Links K) e f S) :
    (∀ x, ∃ w, Temperature.Response K e f x 3 2 w) ↔
    ∀ w : F, Cone w → ∃ p : F, Cone p ∧ p*p=w := by
  refine Iff.trans ?_ (polar_heat_norm F)
  constructor
  · intro all v
    obtain ⟨x,dx⟩ := rows_graph_right law.spine s v
    exact (polar_heat_response law s dx).mp (all x)
  intro temps x
  obtain ⟨v,dx⟩ := rows_graph_left law.spine s x
  exact (polar_heat_response law s dx).mpr (temps v)

theorem polar_heat_asymmetry (law : ReturnsAt K e f o)
    (s : rows_graph_axis (Links K) e f S) :
    (∃ x y a b, K x y a ∧ K y x b ∧ a≠b) ↔
      ∃ x y : Pt F, compactPoint x y ≠ compactPoint y x := by
  constructor
  · rintro ⟨x,y,a,b,xy,yx,ne⟩
    obtain ⟨u,dx⟩ := rows_graph_left law.spine s x
    obtain ⟨v,dy⟩ := rows_graph_left law.spine s y
    have sa := (rows_graph_tables law s dx dy a).1.mp xy
    have sb := (rows_graph_tables law s dy dx b).1.mp yx
    exact ⟨u,v,fun eq => ne (rows_graph_injective law.spine s (eq ▸ sa) sb)⟩
  rintro ⟨u,v,ne⟩
  obtain ⟨x,dx⟩ := rows_graph_right law.spine s u
  obtain ⟨y,dy⟩ := rows_graph_right law.spine s v
  obtain ⟨a,sa⟩ := s.2.1 (compactPoint u v).1
  obtain ⟨b,sb⟩ := s.2.1 (compactPoint v u).1
  refine ⟨x,y,a,b,(rows_graph_tables law s dx dy a).1.mpr sa,
    (rows_graph_tables law s dy dx b).1.mpr sb,?_⟩
  rintro rfl
  exact ne (pair_eq (rows_graph_single law.spine s sa sb) rfl)

theorem polar_heat_lift (law : ReturnsAt K e f o)
    (s : rows_graph_axis (Links K) e f S) :
    ((∀ x, ∃ w, Temperature.Response K e f x 3 2 w) ∧
      ∃ x y a b, K x y a ∧ K y x b ∧ a≠b) ↔
    polar_lift_rule F ∧ (∀ x : F, x†=x → Cone x ∨ Cone (-x)) := by
  have mid := (polar_heat_read law s).trans (polar_heat_signs F)
  have phase := (polar_lift_iff F).trans (asymmetric_iff F)
  constructor
  · rintro ⟨heat,asym⟩
    obtain ⟨stable,sign⟩ := mid.mp heat
    exact ⟨phase.mpr ⟨stable,(polar_heat_asymmetry law s).mp asym⟩,sign⟩
  rintro ⟨lift,sign⟩
  obtain ⟨stable,asym⟩ := phase.mp lift
  exact ⟨mid.mpr ⟨stable,sign⟩,(polar_heat_asymmetry law s).mpr asym⟩

#print axioms polar_heat_signs
#print axioms polar_heat_read
#print axioms polar_heat_asymmetry
#print axioms polar_heat_lift
end Concise.FieldModel.PolarLift
