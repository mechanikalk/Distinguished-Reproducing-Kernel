import AlignBase

/- A positive threshold transfers by its Gaussian code. To transport a
   bound we only need to rule out a strictly positive rational gap in
   the other direction. Its two finite endpoints determine that gap. -/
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

theorem common_positive (h : Three Q e f i) (k : Three R l m j')
    (g : Profile.Common Q e f i R l m j' x p) :
    Flow.Positive Q e x ↔ Flow.Positive R l p := by
  apply (Flow.positive_code h x).trans
  apply Iff.trans _ (Flow.positive_code k p).symm
  exact exists_congr fun z => and_congr
    (and_congr (int_less_iff h k (.nat 0) (.lit z.re)) (int_equal_iff h k (.lit z.im) (.nat 0)))
    (g.encoded h k z)

theorem common_bound (h : Three Q e f i) (k : Three R l m j')
    (m1 : Mobile Q e f i) (m2 : Mobile R l m j')
    (g : Profile.Common Q e f i R l m j' x p)
    (cut : Profile.Common Q e f i R l m j' y q)
    (pos : Flow.Positive Q e y) (bound : Bound Q e f x y) : Bound R l m p q := by
  have turn := (Basis.intrinsic_iff.mpr k).turning
  have site := (Flow.site_drawn k p).mpr (g.flip.drawn k)
  obtain ⟨b,nb,pb⟩ := ratio_pair_norm m2 turn (site_ratio_pair m2 turn site)
  rcases norm_ratio_cut m2 nb pb ((common_positive h k cut).mp pos) with ok | ⟨_,pg,gap⟩
  · exact ok
  obtain ⟨a,_,na,_⟩ := id bound
  obtain ⟨_,ca,ma⟩ := id na
  obtain ⟨_,cb,mb⟩ := nb
  have norms := (g.star h k ca cb).times h k g ma mb
  obtain ⟨o,ho⟩ := m1.tests.origin
  obtain ⟨_,sub⟩ := m1.panel.moves.solve ho cut.axis norms.axis
  have pd := (common_positive h k (norms.difference h k cut sub gap)).mpr pg
  have spine := spine_of_panel m1.panel ho m1.homogeneous
  have anchor := anchor_of_panel m1.panel
  have le := norm_bound_le spine anchor na bound
  have ge : NormBelow Q e f y a := ⟨_,norm_represented spine anchor (pos_rep m1 pd),sub⟩
  exact False.elim (((norm_strict spine sub).mpr (pos_nonzero m1 pd)) (norm_antisymm spine ge le))

#print axioms common_positive
#print axioms common_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
