import NativeRoleTwinContact
import NativeRoleTwinPlain

/-! The supported solution still calls for a representative of the contact correspondence, plus coverage and settling. The two geometric readings themselves require none of these three conditions. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l d m n : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}


variable {M N D : X → X → Prop}

theorem shared_representative_levels :
    SupportedWhole Q e f i ∧ Direction.Sweep Q e ↔
      (∃ o, SharedEdge Q e f o) ∧ PhaseImage Q e i ∧
        TwinRepresentative Q e f ∧ Continuity.Cover Q e ∧ Continuity.Settled Q e := by
  apply whole_levels.trans
  constructor
  · rintro ⟨⟨o,g⟩,ph,c,h⟩
    exact ⟨⟨o,g⟩,ph,g.contact_iff.mp c,h⟩
  rintro ⟨⟨o,g⟩,ph,c,h⟩
  exact ⟨⟨o,g⟩,ph,g.contact_iff.mpr c,h⟩

theorem shared_representative_exists :
    (∃ j, SupportedWhole Q e f j ∧ Direction.Sweep Q e) ↔
      (∃ o, SharedEdge Q e f o) ∧ TwinRepresentative Q e f ∧
        Continuity.Cover Q e ∧ Continuity.Settled Q e := by
  apply whole_exists.trans
  constructor
  · rintro ⟨⟨o,K,g,eq⟩,c,h⟩
    have s := shared_iff.mpr ⟨K,g,eq⟩
    exact ⟨⟨o,s⟩,s.contact_iff.mp c,h⟩
  rintro ⟨⟨o,s⟩,c,h⟩
  obtain ⟨K,g,eq⟩ := shared_iff.mp s
  exact ⟨⟨o,K,g,eq⟩,s.contact_iff.mpr c,h⟩

theorem pair_regenerate_decode (site : IncidenceSite (KernelEdges K) e f o)
    (live : Populated K) (eq : Agree K (Regenerate K e f o))
    (r : PairReversal (KernelEdges K) e) :
    let Q := KernelEdges K
    ShearArithmetic Q e f ∧
    ∀ L, ProjectionTable Q e f o L →
      ShearDecoder L Q e f o ∧ Agree (TableReturn L) L ∧
        Agree (GraphKernel L true) K ∧
        Agree (GraphKernel L false) (ReverseValue Q e K) := by
  have g := pair_regenerate_iff.mp ⟨site,live,eq,r⟩
  have v := (reapply_iff.mp g).2
  have tests := (retained_at site live eq).reversal_tests ((unit_reversal_iff g.spine).mpr
    (pair_reversal_order g.spine r))
  refine ⟨(measured_iff.mpr tests).arithmetic,?_⟩
  intro L t
  obtain ⟨a,b,c,d⟩ := projection_decoder tests t
  exact ⟨a,b,fun x y z => (c x y z).trans (v x y z).symm,
    fun x y z => (d x y z).trans (reverse_agree v x y z).symm⟩

#print axioms shared_representative_levels
#print axioms shared_representative_exists
#print axioms pair_regenerate_decode
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
