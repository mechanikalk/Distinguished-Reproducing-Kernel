import ReturnHomogeneousMetric
import ReturnSingleLiteral

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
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

open HistoricalGram
variable {s : Bool} {q r : X} {A B C U V W : X × X × X}


/-- All signed homogeneous directions, including vectors outside the affine
chart, have unique incidence projections along each non-null pole. The
normalized component readings on the chart agree with the recovered metric. -/
theorem hg_from_return (proof : Concise.ContactInput.datum Q) :
    ∃ (e o : X) (D : X → X → Prop) (Y : Type) (R : Y → Y → Prop)
      (G : X → Y → Prop) (E I O : Y),
      sc_pair Q D D ∧ Bridge (ProbeHit Q D) R G ∧ G e E ∧ G o O ∧
      Spine R E I O ∧ Anchor R E ∧ Abelian R E I ∧
      (∀ s A B, hg_vector R E A → hg_vector R E B →
        ∃ u v a b, hg_form R E I s A A u ∧ hg_form R E I s B B v ∧
          hg_form R E I s A B a ∧ hg_form R E I s B A b ∧
          (¬ Origin R v → ∃ U W k m r, hg_project R E I O s A B U W k ∧
            (∀ C V j, hg_project R E I O s A B C V j → C=U ∧ V=W ∧ j=k) ∧
            hg_vector R E U ∧ hg_vector R E W ∧
            hg_form R E I s U W O ∧ hg_form R E I s W U O ∧
            hg_form R E I s W W m ∧ hg_form R E I s U U r ∧
            hg_form R E I s A W m ∧ hg_form R E I s W A m ∧
            hg_form R E I s A U r ∧ hg_form R E I s U A r ∧
            Times R E I k v a ∧ Times R E I k b m ∧ Plus R E I m r u ∧
            Adjoint R E I m m ∧ Adjoint R E I r r)) ∧
      (∀ x y, ∃ a b c d, Grid R E I a b x ∧ Grid R E I c d y ∧
        ∀ s q t, Projective.metric R E s x y q t ↔ hg_read R E I O s (E,a,b) (E,c,d) q t) := by
  have ok := pmx_contact_iff.mp (ent_iff.mp (sgl_iff.mp (sgl_literal.mp proof)))
  obtain ⟨e,o,D,Y,R,G,E,I,O,pair,bridge,de,dz,p,anc,comm,_⟩ := HistoricalGram.from_datum ok
  refine ⟨e,o,D,Y,R,G,E,I,O,pair,bridge,de,dz,p,anc,comm,?_,?_⟩
  · intro s A B ha hb
    obtain ⟨_,_,aa⟩ := hg_value p s ha ha
    obtain ⟨_,_,bb⟩ := hg_value p s hb hb
    obtain ⟨_,_,ab⟩ := hg_value p s ha hb
    obtain ⟨_,_,ba⟩ := hg_value p s hb ha
    exact ⟨_,_,_,_,aa,bb,ab,ba,hg_split p ha hb aa bb ab ba⟩
  intro x y
  obtain ⟨_,_,g⟩ := p.cover x
  obtain ⟨_,_,h⟩ := p.cover y
  exact ⟨_,_,_,_,g,h,hg_metric p anc comm g h⟩

#print axioms hg_from_return

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
