import NativeCompleteRealize

/-! Classify all the admissible tables before the orbit return test. The clock is free to stop at any positive generated step. -/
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


variable {M N D : X → X → Prop} {h : X} {B W : X → Prop} {A : X → X → X → X → Prop}

theorem change_reading (v : Agree K L) (o x z : X) :
    OriginReading K o x z ↔ OriginReading L o x z := by
  have row (b) : ConstantRow K o b ↔ ConstantRow L o b :=
    ⟨fun h y => (v o y b).mp (h y),fun h y => (v o y b).mpr (h y)⟩
  exact and_congr (exists_congr row)
    (forall_congr' fun b => imp_congr (row b) (v x b z))

theorem survey_change (g : SurveyInput Q K e f o) (v : Agree K L) : SurveyInput Q L e f o := by
  obtain ⟨edge,ho,sy,sec,ax,moves,keep,M,h,t,m,me,mh,clock,rule⟩ := g
  refine ⟨?_,ho,sy,sec,ax,?_,?_,M,h,t,m,me,mh,clock,?_⟩
  · rintro x y ⟨z,b,l,c⟩
    exact edge x y ⟨z,b,(v x y z).mpr l,fun y => (v z y b).mpr (c y)⟩
  · intro x
    obtain ⟨_,_,m,r⟩ := moves x
    exact ⟨_,_,(transport_labels v).mp m,r⟩
  · intro x y u w k z
    exact (v x y z).symm.trans ((keep x y u w k z).trans (v u w z))
  intro x b rx mb z
  exact (change_reading v o x z).symm.trans (rule x b rx mb z)

theorem survey_iff :
    SurveyInput Q K e f o ↔ DualTests Q e f o ∧
     ∃ h t, Plus Q e f e e h ∧ PositiveTrack Q e f o h t ∧ Agree K (AtClock Q e f o h t) := by
  refine ⟨fun g => ⟨g.near.tests,survey_class g⟩,?_⟩
  rintro ⟨d,h,t,two,clock,k⟩
  have p := d.1.geometry.spine
  have a := d.1.geometry.anchor
  exact survey_change (at_survey p a ((dilation_abelian p a).mp d.2) two clock)
    (fun x y z => (k x y z).symm)

theorem clocks_distinct (p : Spine Q e f o) (a : Anchor Q e) (c : Abelian Q e f)
    (two : Plus Q e f e e h) (u : PositiveTrack Q e f o h t) (v : PositiveTrack Q e f o h w) :
    Agree (AtClock Q e f o h t) (AtClock Q e f o h w) ↔ t=w := by
  refine ⟨fun g => (at_diagonal p a c two v t).mp ((g e e t).mp
    ((at_diagonal p a c two u t).mpr rfl)),?_⟩
  rintro rfl
  exact fun _ _ _ => Iff.rfl

#print axioms change_reading
#print axioms survey_change
#print axioms survey_iff
#print axioms clocks_distinct
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
