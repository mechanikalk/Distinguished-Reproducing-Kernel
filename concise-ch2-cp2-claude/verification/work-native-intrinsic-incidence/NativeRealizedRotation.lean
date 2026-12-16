import NativePointState
import NativeUnmarkedSelection

/-! A frame on a relabeled incidence chart supplies its own coordinates,
the four-step rotation, and a point-valued readout for either sign. -/
set_option genInjectivity false
set_option maxHeartbeats 2200000
namespace Concise.NativeIncidenceDiagram
open NativeSelection NativeCompletedScalarAlgebra
open NativeRelationSelection (orthogonal)
open NativeIncidencePlane (ChartMap Origin AddPoint Reciprocal)
variable {X : Type} {Q : X → X → Prop}
variable (l : Relabel (@orthogonal 2) Q) {e f : X} (h : Frame Q e f)
include l h

theorem chart_of_frame : ∃ C : ChartMap Q, C.E=e ∧ C.F=f := by
  obtain ⟨a,rfl⟩ := l.onto e
  obtain ⟨b,rfl⟩ := l.onto f
  obtain ⟨ha,hb,hab⟩ := (frame_iff _ _).mp ((l.frame a b).mpr h)
  obtain ⟨C,he,hf,_⟩ := coordinates ha hb hab
  let D : ChartMap Q := {
    atPoint := fun x => l.send (C.atPoint x)
    onto := by
      intro x
      obtain ⟨u,rfl⟩ := l.onto x
      obtain ⟨p,q,rfl⟩ := C.onto u
      exact ⟨p,q,rfl⟩
    inj := fun eq => C.inj (l.inj eq)
    incidence := fun x y => (l.respects _ _).symm.trans (C.incidence x y) }
  exact ⟨D,congrArg l.send he,congrArg l.send hf⟩

theorem rotation_of_frame : ∃ r : Relabel Q Q, Rotation Q e f r := by
  obtain ⟨C,rfl,rfl⟩ := chart_of_frame l h
  have existsTurn (x : X) : ∃ y, Turn Q C.E C.F x y := by
    obtain ⟨a,b,rfl⟩ := C.exists_xy x
    exact ⟨_,(turn_xy C a b _).mpr rfl⟩
  let k := fun x => Classical.choose (existsTurn x)
  have action (a b : Scalar) : k (C.xy a b)=C.xy b (-a) :=
    (turn_xy C a b _).mp (Classical.choose_spec (existsTurn _))
  have four (x : X) : k (k (k (k x)))=x := by
    obtain ⟨a,b,rfl⟩ := C.exists_xy x
    rw [action,action,action,action,C.xy_iff]
    constructor <;> grind only
  let r : Relabel Q Q := {
    send := k
    inj := by
      intro x y he
      exact (four x).symm.trans ((congrArg (fun z => k (k (k z))) he).trans (four y))
    onto := fun x => ⟨k (k (k x)),four x⟩
    respects := by
      intro x y
      obtain ⟨a,b,rfl⟩ := C.exists_xy x
      obtain ⟨c,d,rfl⟩ := C.exists_xy y
      rw [action,action,C.incident,C.incident,star_neg]
      grind only }
  refine ⟨r,⟨h,?_⟩,four,?_⟩
  · intro x y
    obtain ⟨a,b,rfl⟩ := C.exists_xy x
    exact (turn_xy C a b y).trans (iff_of_eq (congrArg (fun z => y=z) (action a b).symm))
  · change k (k (C.xy 1 0))≠C.xy 1 0
    rw [action,action,Ne,C.xy_iff]
    intro he
    have hn := he.1
    exact NativeCauchyScalars.two_ne_zero (by grind only)

omit l h in
private theorem value (C : ChartMap Q) (sign : Bool) (x y : X) :
    ∃ v, ∀ z, SignedVolume Q C.E C.F sign x y z ↔ z=v := by
  obtain ⟨a,b,rfl⟩ := C.exists_xy x
  obtain ⟨c,d,rfl⟩ := C.exists_xy y
  cases sign with
  | true => exact ⟨_,volume_iff C a b c d⟩
  | false =>
    have neg (w : X) : AddPoint Q C.E C.F (C.xy a b) w (C.axisPoint 0) ↔ w=C.xy (-a) (-b) := by
      obtain ⟨p,q,rfl⟩ := C.exists_xy w
      rw [C.addPoint,ChartMap.axisPoint,C.xy_iff,C.xy_iff]
      grind only
    refine ⟨C.axisPoint (((1+((-a)*star c+(-b)*star d))^3)⁻¹),fun z => ?_⟩
    change (∃ o, Origin Q o ∧ ∃ w, AddPoint Q C.E C.F (C.xy a b) w o ∧
      ∃ t, Volume Q C.E C.F w (C.xy c d) t ∧ Reciprocal Q C.E C.F t z) ↔ _
    simp only [C.origin,exists_eq_left,neg,volume_iff,C.reciprocal]

omit l h in
private theorem zero_volume (C : ChartMap Q) (x y : X) :
    Volume Q C.E C.F x y (C.axisPoint 0) ↔ Q x y := by
  obtain ⟨a,b,rfl⟩ := C.exists_xy x
  obtain ⟨c,d,rfl⟩ := C.exists_xy y
  have hz (u : Scalar) : u^3=0 ↔ u=0 := by
    rw [show u^3=u*u*u by grind only,mul_eq_zero_iff,mul_eq_zero_iff]
    exact ⟨fun h => h.elim (fun p => p.elim id id) id,fun h => .inr h⟩
  rw [volume_iff,C.axis_eq,C.incident,eq_comm,hz]

theorem readout_of_frame (sign : Bool) : ∃ k, Readout Q e f sign k := by
  obtain ⟨C,rfl,rfl⟩ := chart_of_frame l h
  let k := fun x y => Classical.choose (value C sign x y)
  have hk (x y z : X) : SignedVolume Q C.E C.F sign x y z ↔ z=k x y :=
    Classical.choose_spec (value C sign x y) z
  refine ⟨k,hk,?_⟩
  intro hs x y
  have he := hk x y (C.axisPoint 0)
  rw [hs] at he
  exact (C.origin _).trans (eq_comm.trans (he.symm.trans (zero_volume C x y)))

#print axioms chart_of_frame
#print axioms rotation_of_frame
#print axioms readout_of_frame
end Concise.NativeIncidenceDiagram
