import NativeKernelLanguage
import NativePointOrbit

/-! A compact output identifies the original incidence relation and the
first point of its own frame. A second output identifies the other point,
hence the motion and both complete signed readouts. -/
set_option genInjectivity false
set_option maxHeartbeats 2600000
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (Origin ChartMap)
open NativeSelection (Vec smul overlap)
open NativeRelationSelection (orthogonal)
open NativeCompletedScalarAlgebra (Scalar zero_ne_one star_zero)
variable {X I : Type} {Q : X → X → Prop} {e f : X} {k j : X → X → X}

theorem constant_origin (C : ChartMap Q) (hk : Readout Q C.E C.F true k) (x : X) :
    ConstantRow k x ↔ Origin Q x := by
  constructor
  · intro h y hxy
    have hz : Origin Q (k x (C.axisPoint 0)) :=
      (h y _ ▸ (hk.2 rfl x y).mpr hxy)
    have h0 := (hk.2 rfl _ _).mp hz
    obtain ⟨a,b,rfl⟩ := C.exists_xy x
    rw [ChartMap.axisPoint,C.incident,star_zero] at h0
    exact zero_ne_one (by grind only)
  · intro h
    rw [(C.origin _).mp h]
    have he (y : X) : k (C.axisPoint 0) y=C.E := by
      obtain ⟨a,b,rfl⟩ := C.exists_xy y
      apply Eq.symm
      apply (hk.1 _ _ _).mp
      apply (volume_iff C 0 0 a b _).mpr
      rw [show (1+(0*NativeCompletedScalarAlgebra.star a+0*NativeCompletedScalarAlgebra.star b))^3=
        (1 : Scalar) by grind only]
      rfl
    exact fun z w => (he z).trans (he w).symm

theorem read_origin (C : ChartMap Q) (hk : Readout Q C.E C.F true k) :
    k (C.axisPoint 0) (C.axisPoint 0)=C.E := by
  apply Eq.symm
  apply (hk.1 _ _ _).mp
  apply (volume_iff C 0 0 0 0 _).mpr
  rw [star_zero,show (1+(0*0+0*0))^3=(1 : Scalar) by grind only]
  rfl

variable (l : Relabel (@orthogonal 2) Q)
include l

theorem recover (h : Frame Q e f) (hk : Readout Q e f true k) :
    (∀ x y, Recovered k x y ↔ Q x y) ∧ ∀ a, Axis k a ↔ a=e := by
  obtain ⟨C,rfl,rfl⟩ := chart_of_frame l h
  refine ⟨fun x y => (constant_origin C hk _).trans (hk.2 rfl x y),fun a => ?_⟩
  constructor
  · rintro ⟨o,ho,rfl⟩
    obtain rfl := (C.origin o).mp ((constant_origin C hk o).mp ho)
    exact read_origin C hk
  · rintro rfl
    exact ⟨_,(constant_origin C hk _).mpr ((C.origin _).mpr rfl),read_origin C hk⟩

theorem returned_relation (h : Frame Q e f) (hk : Readout Q e f true k) : Recovered k=Q :=
  funext fun x => funext fun y => propext ((recover l h hk).1 x y)

theorem reflection_after_turn {x : X} (h : Frame Q e f) (ht : Turn Q e f e x) (y : X) :
    Reflect Q x y ↔ y=f := by
  obtain ⟨a,rfl⟩ := l.onto e
  obtain ⟨b,rfl⟩ := l.onto f
  obtain ⟨p,rfl⟩ := l.onto x
  obtain ⟨q,rfl⟩ := l.onto y
  have hf := (l.frame _ _).mpr h
  have he := ((turn_iff hf _ _).mp ((l.turn _ _ _ _).mpr ht)).trans (frame_image hf)
  have hu : overlap b b=1 := ((frame_iff _ _).mp hf).2.1
  have hv : smul (-1) p=b := by
    rw [he]
    funext i
    unfold smul
    grind only
  have hp : p≠NativeSelection.zeroVec 2 := by
    intro hz
    have hb : b=NativeSelection.zeroVec 2 := by
      rw [← hv,hz]
      funext i
      unfold smul NativeSelection.zeroVec
      grind only
    rw [hb,NativeSelection.overlap_zero] at hu
    exact zero_ne_one hu
  rw [← l.reflect,reflect_iff,hv]
  exact ⟨fun hy => congrArg l.send hy.2,fun hy => ⟨hp,l.inj hy⟩⟩

variable {s t : PointState X I}

theorem recover_pair (hs : Step Q true s k t)
    (ht : Frame Q t.e t.f) (hj : Readout Q t.e t.f true j) :
    Recovered k=Q ∧ (∀ a, Axis k a ↔ a=s.e) ∧ (∀ b, OtherAxis k j b ↔ b=s.f) ∧
    (∀ x y, Motion k j x y ↔ Turn Q s.e s.f x y) ∧
    (∀ sign x y z, Output k j sign x y z ↔ SignedVolume Q s.e s.f sign x y z) := by
  obtain ⟨g,hg⟩ := readout_of_frame l hs.1 true
  have hk : Readout Q s.e s.f true k := by
    have eq (x y : X) := (hg.1 _ _ _).mp (hs.2.1 x y)
    exact ⟨fun x y z => by rw [eq]; exact hg.1 x y z,
      fun h x y => by rw [eq]; exact hg.2 h x y⟩
  have hQ := returned_relation l hs.1 hk
  have he := (recover l hs.1 hk).2
  have hf (b : X) : OtherAxis k j b ↔ b=s.f := by
    unfold OtherAxis
    rw [hQ]
    constructor
    · rintro ⟨a,ha,hr⟩
      rw [((recover l ht hj).2 a).mp ha] at hr
      exact (reflection_after_turn l hs.1 hs.2.2.1 b).mp hr
    · rintro rfl
      exact ⟨_,((recover l ht hj).2 _).mpr rfl,
        (reflection_after_turn l hs.1 hs.2.2.1 _).mpr rfl⟩
  refine ⟨hQ,he,hf,?_,?_⟩
  · intro x y
    unfold Motion
    rw [hQ]
    constructor
    · rintro ⟨a,b,ha,hb,hxy⟩
      rw [(he a).mp ha,(hf b).mp hb] at hxy
      exact hxy
    · exact fun hxy => ⟨_,_,(he _).mpr rfl,(hf _).mpr rfl,hxy⟩
  · intro sign x y z
    unfold Output
    rw [hQ]
    constructor
    · rintro ⟨a,b,ha,hb,hxy⟩
      rw [(he a).mp ha,(hf b).mp hb] at hxy
      exact hxy
    · exact fun hxy => ⟨_,_,(he _).mpr rfl,(hf _).mpr rfl,hxy⟩

#print axioms recover
#print axioms recover_pair
end Concise.NativeIncidenceDiagram
