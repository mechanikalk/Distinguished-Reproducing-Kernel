import NativeIncidence

/-! One incidence formulation for the same signed family and every
tested orbit. The survival conclusions use the numerical checker
on the sections occupied by the sampling certificates. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 1800000
namespace Concise.NativeIncidence
open NativeSelection (Vec ChartKernel vector)
open NativeReturnObservations (EquationsOnLoops transition Loop compact pull)
open NativeJointSigned (Family Input direction partner successor orbit)
open NativeAdmittedInputs (Rows input)
open NativeChartEquations (answers calculated)
open NativeSignedMembership (SixIndex SixAt Event)
open NativeProbeMembership (prepare Stored)
open NativeProbeChecker (evidenceCode)
open NativeFourFamilySearch (Candidate Search)
universe u
variable {I : Type} {sign : Bool}

def Equations (f : Family I) : Prop :=
  ∀ m (u v : Vec m) (k : ChartKernel true m) (h : Fixed u v k) sign (r : Rows I),
    let w := transition ((fixed_iff u v k).mp h)
    answers f (input w sign r)=calculated w sign r

theorem equations_iff (f : Family I) : Equations f ↔ EquationsOnLoops f :=
  ⟨fun h m u v k hl => h m u v k ((fixed_iff _ _ _).mpr hl),
    fun h m u v k hf => h m u v k ((fixed_iff _ _ _).mp hf)⟩

theorem reproduces (f : Family I) (hf : Equations f) (s : Input sign I) :
    let u := vector (direction s)
    let v := vector (partner s)
    Fixed u v (compact f) ∧ ∀ t, Incident u v (compact f) t := by
  intro u v
  have hl : Loop u v (compact f) :=
    NativeReturnObservations.reproduced _ ((equations_iff _).mp hf) s
  have h := (fixed_iff _ _ _).mpr hl
  refine ⟨h,?_⟩
  have hi := (consequences h.1).2.1
  rw [hl.1] at hi
  rw [NativeReturnObservations.entering hl]
  exact hi

def Accepts (m : Nat) : Prop := ∃ (u v : Vec m) (k : ChartKernel true m), Test u v k
def Stable (m : Nat) : Prop := ∃ (u v : Vec m) (k : ChartKernel true m), Fixed u v k

theorem history (f : Family (SixIndex I)) (hf : Equations f) (s : Input sign I) (t : Nat) :
    let a := orbit (prepare s evidenceCode) t
    Event f a (successor a) ∧ SixAt a ∧ (∀ n, Stored a n) ∧
    Fixed (vector (direction a)) (vector (partner a)) (compact f) ∧
    (∀ z, Incident (vector (direction a)) (vector (partner a)) (compact f) z) ∧
    ∀ c : Candidate, (Search.{u} Accepts c ↔ c=.complex 2) ∧
      (Search.{u} Stable c ↔ c=.complex 2) := by
  intro a
  have hr := (NativeReturnObservations.simultaneous.{u} _).mp ((equations_iff _).mp hf)
  obtain ⟨he,h₆,hs,_,hc⟩ := hr.2 sign s t
  have h := reproduces f hf a
  refine ⟨he,h₆,hs,h.1,h.2,?_⟩
  have ha : Accepts=NativeReturnObservations.OnFirst := by
    funext m
    unfold Accepts NativeReturnObservations.OnFirst
    simp only [test_iff]
  have hb : Stable=NativeReturnObservations.Repeated := by
    funext m
    unfold Stable NativeReturnObservations.Repeated
    simp only [fixed_iff]
  rw [ha,hb]
  exact hc

theorem unique_solution (I : Type) :
    ∃ f : Family (SixIndex I), Equations f ∧ NativeFamilySelection.Solution.{u} f ∧
      NativeReturnObservations.Recovers.{u} f ∧ ∀ g, Equations g → g=f := by
  obtain ⟨f,hf,hs,hr,hu⟩ := NativeReturnObservations.unique_solution.{u} I
  exact ⟨f,(equations_iff _).mpr hf,hs,hr,fun g hg => hu g ((equations_iff _).mp hg)⟩

end Concise.NativeIncidence
