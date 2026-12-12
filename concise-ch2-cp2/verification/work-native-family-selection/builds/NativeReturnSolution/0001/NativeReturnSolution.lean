import NativeFamilySelection
import NativeFirstPull
import NativeReturnControls
import NativeProfileControl
import NativeRepeatControl

/-! A formulation in terms of one unknown compact kernel, its pullbacks
and its two measured entries. A solution reproduces the tests on its own
kernel and moving pair. No dimension, phase, unit, trace, or initial
admission witness is a field of the loop. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000
namespace Concise.NativeReturnObservations
open NativeSelection (Vec ChartKernel point vector point_kernel)
open NativeJointSigned (Family Input orbit successor direction partner)
open NativeChartEquations (answers calculated Equations)
open NativeAdmittedInputs (Rows input)
open NativeSignedMembership (SixIndex Event SixAt)
open NativeProbeMembership (prepare Stored reduce_from_stored)
open NativeProbeChecker (evidenceCode)
open NativeFourFamilySearch (Candidate Search)
universe u
variable {I : Type} {sign : Bool}

/-- Equality is tested on the full output for each row presentation. -/
def EquationsOnLoops (f : Family I) : Prop :=
  ∀ m (u v : Vec m) (k : ChartKernel true m) (h : Loop u v k) sign (r : Rows I),
    answers f (input (transition h) sign r)=calculated (transition h) sign r

theorem equations_iff (f : Family I) : EquationsOnLoops f ↔ Equations f := by
  constructor
  · intro h m w sign r
    have he := NativeAdmittedInputs.dimension w
    subst m
    exact h 2 w.u w.v (w.K w.source) (of_transition w) sign r
  · exact fun h m _ _ _ hl sign r => h m (transition hl) sign r

def compact (f : Family I) : ChartKernel true 2 := fun x y => f.1 true (point x.val) (point y.val)

theorem reproduced (f : Family I) (hf : EquationsOnLoops f) (s : Input sign I) :
    Loop (vector (direction s)) (vector (partner s)) (compact f) := by
  apply (loop_iff _ _ _).mpr
  refine ⟨NativeSelectedEvents.input_joint s,?_⟩
  rw [NativeChartEquations.unique _ ((equations_iff _).mp hf)]
  exact funext fun x => funext fun y => (point_kernel true x.val y.val).symm

/-- Every generated and admitted input has a presentation of this form. -/
theorem covers (s : Input sign I) :
    ∃ (u v : Vec 2) (k : ChartKernel true 2) (h : Loop u v k) (r : Rows I),
      input (transition h) sign r=s := by
  obtain ⟨w,r,rfl⟩ := NativeAdmittedInputs.input_surjective s
  exact ⟨_,_,_,of_transition w,r,rfl⟩

theorem surviving (s : Input sign (SixIndex I)) (hs : ∀ n, Stored s n) (c : Candidate) :
    (Search.{u} OnFirst c ↔ c=.complex 2) ∧
    (Search.{u} Repeated c ↔ c=.complex 2) := by
  rw [reduce_from_stored s hs,reduce_from_stored s hs]
  have he : (∃ m, c=.complex m ∧ m=2) ↔ c=.complex 2 := by
    constructor
    · rintro ⟨m,rfl,rfl⟩
      rfl
    · exact fun h => ⟨2,h,rfl⟩
  simp only [onFirst_iff,Repeated,dimension_iff,he,and_self]

def Recovers (f : Family (SixIndex I)) : Prop :=
  ∀ sign (s : Input sign I) (t : Nat),
    let a := orbit (prepare s evidenceCode) t
    Event f a (successor a) ∧ SixAt a ∧ (∀ n, Stored a n) ∧
    Loop (vector (direction a)) (vector (partner a)) (compact f) ∧
    ∀ c, (Search.{u} OnFirst c ↔ c=.complex 2) ∧
      (Search.{u} Repeated c ↔ c=.complex 2)

theorem simultaneous (f : Family (SixIndex I)) :
    EquationsOnLoops f ↔ NativeFamilySelection.Solution.{u} f ∧ Recovers.{u} f := by
  have h := (equations_iff _).trans (NativeFamilySelection.solution_iff.{u} f).symm
  refine ⟨fun hf => ⟨h.mp hf,?_⟩,fun hh => h.mpr hh.1⟩
  intro sign s t
  obtain ⟨he,h₆,hs,_⟩ := (h.mp hf).selection sign s t
  exact ⟨he,h₆,hs,reproduced f hf _,surviving _ hs⟩

theorem unique_solution (I : Type) :
    ∃ f : Family (SixIndex I), EquationsOnLoops f ∧ NativeFamilySelection.Solution.{u} f ∧
      Recovers.{u} f ∧ ∀ g, EquationsOnLoops g → g=f := by
  obtain ⟨f,hf,hu⟩ := NativeFamilySelection.unique_solution.{u} I
  have he := (equations_iff f).mpr ((NativeFamilySelection.solution_iff f).mp hf)
  exact ⟨f,he,hf,((simultaneous.{u} f).mp he).2,fun g h => hu g ((equations_iff _).mp h)⟩

end Concise.NativeReturnObservations
