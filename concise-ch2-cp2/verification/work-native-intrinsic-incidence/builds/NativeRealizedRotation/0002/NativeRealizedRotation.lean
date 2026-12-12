import NativePointState
import NativeUnmarkedSelection

/-! A frame on a relabeled incidence chart supplies its own coordinates,
the four-step rotation, and a point-valued readout for either sign. -/
set_option genInjectivity false
set_option maxHeartbeats 2200000
namespace Concise.NativeIncidenceDiagram
open NativeSelection NativeCompletedScalarAlgebra
open NativeRelationSelection (orthogonal)
open NativeIncidencePlane (ChartMap KernelGraph)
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
  obtain ⟨a,rfl⟩ := l.onto e
  obtain ⟨b,rfl⟩ := l.onto f
  have hab := (l.frame a b).mpr h
  let g := generator a b
  let k := fun x => l.send (g (Classical.choose (l.onto x)))
  have carry (x : Vec 2) : l.send (g x)=k (l.send x) :=
    congrArg (fun y => l.send (g y)) (l.inj (Classical.choose_spec (l.onto (l.send x)))).symm
  have four (x : X) : k (k (k (k x)))=x := by
    obtain ⟨u,rfl⟩ := l.onto x
    rw [← carry u,← carry (g u),← carry (g (g u)),← carry (g (g (g u)))]
    exact congrArg l.send (motion_laws hab u u).2.2.1
  let r : Relabel Q Q := {
    send := k
    inj := by
      intro x y he
      exact (four x).symm.trans ((congrArg (fun z => k (k (k z))) he).trans (four y))
    onto := fun x => ⟨k (k (k x)),four x⟩
    respects := by
      intro x y
      obtain ⟨u,rfl⟩ := l.onto x
      obtain ⟨v,rfl⟩ := l.onto y
      rw [← carry,← carry,← l.respects,← l.respects]
      exact (motion_laws hab u v).1.symm }
  refine ⟨r,(l.presents carry a b).mp (unique_motion hab).1,four,?_⟩
  change k (k (l.send a))≠l.send a
  rw [← carry a,← carry (g a)]
  intro he
  have ha : smul (-1) a=a := (motion_laws hab a a).2.1.symm.trans (l.inj he)
  have eq := congrArg (fun x => overlap x a) ha
  change overlap (smul (-1) a) a=overlap a a at eq
  rw [overlap_smul_left,((frame_iff _ _).mp hab).1] at eq
  exact NativeCauchyScalars.two_ne_zero (by grind only)

theorem readout_of_frame (sign : Bool) : ∃ k, Readout Q e f sign k := by
  obtain ⟨C,rfl,rfl⟩ := chart_of_frame l h
  let k := fun x y => Classical.choose (C.kernel_unique sign x y)
  have hk (x y z : X) : KernelGraph Q C.E C.F sign x y z ↔ z=k x y := by
    have he := Classical.choose_spec (C.kernel_unique sign x y)
    exact ⟨he.2 z,fun hz => hz.symm ▸ he.1⟩
  refine ⟨k,fun x y z => (same_kernel C sign x y z).trans (hk x y z),?_⟩
  intro hs x y
  have he := hk x y (C.axisPoint 0)
  rw [hs] at he
  exact (C.origin _).trans (eq_comm.trans (he.symm.trans
    (C.compact_zero x y _ ((C.origin _).mpr rfl))))

#print axioms chart_of_frame
#print axioms rotation_of_frame
#print axioms readout_of_frame
end Concise.NativeIncidenceDiagram
