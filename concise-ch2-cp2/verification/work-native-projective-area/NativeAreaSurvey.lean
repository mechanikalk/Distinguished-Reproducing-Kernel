import NativeAreaReflection
import NativeAreaDecode
import NativeAreaTranspose

/-! Reflection and regular observations recover the signed table. The prior probe and curve tests become consequences. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable (p : ReciprocalPanel Q e f i)
include p

theorem survey_iff (clean : ¬ Q e e) (b : Bool) :
    Survey Q e f K b ↔ Agree K (Dual Q e b) := by
  constructor
  · intro test x y z
    refine ⟨survey_sound p clean test,fun g => ?_⟩
    obtain ⟨_,a⟩ := test.1 x y
    exact p.dual_unique (survey_sound p clean test a) g ▸ a
  · intro a
    refine ⟨((Direction.calibrate p b).mp a).1,?_,?_⟩
    · intro x y u v _ _ z w h t opp g j
      exact dual_odd p h t opp ((a x y z).mp g) ((a u v w).mp j)
    · intro h rh nh
      obtain ⟨x,_,form⟩ := chart_form p b rh
      obtain ⟨_,_,d,_⟩ := p.dual_value b x e
      exact ⟨x,e,h,_,form,.inl rfl,(a _ _ _).mpr d,finite_complete p clean form nh d⟩

theorem survey_unique (clean : ¬ Q e e) {b : Bool}
    (left : Survey Q e f K b) (right : Survey Q e f L b) : Agree K L :=
  fun x y z => ((survey_iff p clean b).mp left x y z).trans
    ((survey_iff p clean b).mp right x y z).symm

omit p in
theorem survey_calibration (m : Mobile Q e f i) (b : Bool) :
    Survey Q e f K b ↔ Calibration Q e K b :=
  (survey_iff m.panel (m.bootstrap.clean e) b).trans (calibration_iff m b).symm

omit p in
theorem survey_replay (m : Mobile Q e f i) {b : Bool} (test : Survey Q e f K b) :
    AreaReplay Q e b K :=
  area_replay m ((survey_iff m.panel (m.bootstrap.clean e) b).mp test)

omit p in
theorem survey_state : State K ↔
    ∃ e f b, let Q := TableEdges K
      Planar Q e f ∧ Survey Q e f K b := by
  apply state_iff.trans
  constructor
  · intro raw
    obtain ⟨e,f,_,b,m,_,_,a⟩ := raw.output
    exact ⟨e,f,b,planar_iff.mpr m.plane,(survey_iff m.panel (m.bootstrap.clean e) b).mpr a⟩
  · rintro ⟨e,f,b,d,test⟩
    obtain ⟨_,m⟩ := Direction.plane_iff.mp (planar_iff.mp d)
    exact raw_iff.mpr ⟨_,_,_,_,b,m,(survey_iff m.panel (m.bootstrap.clean e) b).mp test⟩

#print axioms survey_iff
#print axioms survey_unique
#print axioms survey_calibration
#print axioms survey_replay
#print axioms survey_state
end Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw
