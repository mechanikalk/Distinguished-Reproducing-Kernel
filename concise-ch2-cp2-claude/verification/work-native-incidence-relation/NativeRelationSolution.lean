import NativeRelationRecovery
import NativeRelationControls

/-! Select by incidence and then use the decoded overlap in the existing
signed rule. Both stages are tested on every prepared history. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 1900000
namespace Concise.NativeRelationSelection
open NativeSelection NativeCompletedScalarAlgebra
open NativeJointSigned (Family Input direction partner orbit successor)
open NativeAdmittedInputs (Rows input)
open NativeChartEquations (answers calculated)
open NativeSignedMembership (SixIndex Event SixAt)
open NativeProbeChecker (evidenceCode)
open NativeProbeMembership (Stored prepare reduce_from_stored)
open NativeFourFamilySearch (Search Candidate)
open NativeReturnObservations (probe transition)
universe u
variable {m : Nat} {I : Type} {sign : Bool}

def Accepts (m : Nat) := ∃ (u v : Vec m) (P : Relation m), First u v P
def Repeats (m : Nat) := ∃ (u v : Vec m) (P : Relation m), Stable u v P

theorem repeats_iff (m : Nat) : Repeats m ↔ m=2 := by
  constructor
  · rintro ⟨u,v,P,h⟩
    exact dimension h.1
  · intro hm
    obtain ⟨u,v,h⟩ := (joint_iff_two m).mpr hm
    exact ⟨u,v,orthogonal,(stable_iff _ _ _).mpr ⟨h,rfl⟩⟩

theorem accepts_iff (m : Nat) : Accepts m ↔ m=2 := by
  constructor
  · rintro ⟨_,_,_,h⟩
    exact dimension h
  · intro hm
    obtain ⟨u,v,P,h⟩ := (repeats_iff m).mpr hm
    exact ⟨u,v,P,h.1⟩

theorem four_families (c : Candidate) :
    (Search.{u} Accepts c ↔ c=.complex 2) ∧ (Search.{u} Repeats c ↔ c=.complex 2) := by
  rw [NativeFourFamilySearch.only_complex,NativeFourFamilySearch.only_complex]
  have he : (∃ m, c=.complex m ∧ m=2) ↔ c=.complex 2 := by
    constructor
    · rintro ⟨m,rfl,rfl⟩
      rfl
    · exact fun h => ⟨2,h,rfl⟩
  simp only [accepts_iff,repeats_iff,he,and_self]

def evaluate (g : Vec m → Vec m → Scalar) : ChartKernel true m :=
  fun x y => profile true (m+1) (g x.val y.val)

theorem fixed {u v : Vec m} {P : Relation m} (h : Stable u v P)
    {g : Vec m → Vec m → Scalar} (hg : Decodes P g) : NativeIncidence.Fixed u v (evaluate g) := by
  rw [(decodes h _).mp hg]
  exact ((stable_test _ _ _).mp h).2

def Equations (f : Family I) : Prop :=
  ∀ m (u v : Vec m) (P : Relation m) (h : Stable u v P)
    (g : Vec m → Vec m → Scalar) (hg : Decodes P g) sign (r : Rows I),
    let w := transition ((NativeIncidence.fixed_iff _ _ _).mp (fixed h hg))
    answers f (input w sign r)=calculated w sign r

theorem equations_iff (f : Family I) : Equations f ↔ NativeIncidence.Equations f := by
  constructor
  · intro hf m u v k hk sign r
    have he := (NativeIncidence.fixed_characterization _ _ _).mp hk
    have hl := (stable_iff u v orthogonal).mpr ⟨he.1,rfl⟩
    obtain rfl := he.2
    exact hf m u v orthogonal hl overlap ((decodes hl _).mpr rfl) sign r
  · exact fun hf m u v P h g hg => hf m u v (evaluate g) (fixed h hg)

def view (f : Family I) (sign : Bool) (x y : Vec 2) := f.1 sign (point x) (point y)
def zeroSet (f : Family I) : Relation 2 := fun x y => view f true x y=0

theorem reproduced (f : Family I) (hf : Equations f) (s : Input sign I) :
    Stable (vector (direction s)) (vector (partner s)) (zeroSet f) ∧
      (∀ g, Decodes (zeroSet f) g ↔ g=overlap) ∧ Renders (zeroSet f) (view f) := by
  have hi := (equations_iff _).mp hf
  have hj := (NativeIncidence.fixed_characterization _ _ _).mp
    (NativeIncidence.reproduces f hi s).1
  have hv : view f=fun face => kernel face := by
    have hc := (NativeReturnObservations.equations_iff _).mp ((NativeIncidence.equations_iff _).mp hi)
    rw [NativeChartEquations.unique _ hc]
    exact funext fun face => funext fun x => funext fun y => (point_kernel face x y).symm
  have hz : zeroSet f=orthogonal := by
    unfold zeroSet
    rw [hv]
    exact funext fun x => funext fun y =>
      propext (NativeReturnObservations.power_zero (1+overlap x y) 2)
  have hs := (stable_iff _ _ _).mpr ⟨hj.1,hz⟩
  exact ⟨hs,decodes hs,(renders_iff hs _).mpr hv⟩

theorem history (f : Family (SixIndex I)) (hf : Equations f) (s : Input sign I) (t : Nat) :
    let a := orbit (prepare s evidenceCode) t
    Event f a (successor a) ∧ SixAt a ∧ (∀ n, Stored a n) ∧
    Stable (vector (direction a)) (vector (partner a)) (zeroSet f) ∧
    (∀ g, Decodes (zeroSet f) g ↔ g=overlap) ∧ Renders (zeroSet f) (view f) ∧
    ∀ c : Candidate, (Search.{u} Accepts c ↔ c=.complex 2) ∧ (Search.{u} Repeats c ↔ c=.complex 2) := by
  intro a
  obtain ⟨he,h₆,hs,_⟩ := NativeIncidence.history.{u} f ((equations_iff _).mp hf) s t
  obtain ⟨hl,hg,hk⟩ := reproduced _ hf a
  refine ⟨he,h₆,hs,hl,hg,hk,fun c => ?_⟩
  rw [reduce_from_stored a hs,reduce_from_stored a hs]
  have hh := four_families.{u} c
  rw [NativeFourFamilySearch.only_complex,NativeFourFamilySearch.only_complex] at hh
  exact hh

theorem unique_solution (I : Type) :
    ∃ f : Family (SixIndex I), Equations f ∧ NativeFamilySelection.Solution.{u} f ∧
      ∀ g, Equations g → g=f := by
  obtain ⟨f,hf,hs,_,hu⟩ := NativeIncidence.unique_solution.{u} I
  exact ⟨f,(equations_iff _).mpr hf,hs,fun g hg => hu g ((equations_iff _).mp hg)⟩

end Concise.NativeRelationSelection
