import NativeFiniteSampling

/-! All four profiles with their respective actions. Parameter n on
the real and quaternionic branches denotes n+2 homogeneous coordinates.
The real degree is the number of coordinates. The complex parameter is
the unshifted affine dimension and may be zero. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 1300000
namespace Concise.NativeFourFamilySearch
open NativeCarriedConvolution
open NativeSampling (Sampling)
open NativeJointDimension
open NativeSelection (Vec Joint)
universe u

inductive Candidate where
  | real (n : Nat)
  | complex (m : Nat)
  | quaternionic (n : Nat)
  | octonionic
deriving DecidableEq

/-- The noncomplex alternatives need the compact convolution to work.
The search permits any one common sampler and arbitrary real sample labels.
Its type need not be finite. -/
def Search (complexTest : Nat → Prop) : Candidate → Prop
  | .real n => ∃ (Ω : Type u) (S : Sampling Ω) (label : Ω → RealPoint (n+2)),
      Admits (realRule n (n+2) S label)
  | .complex m => complexTest m
  | .quaternionic n => ∃ (Ω : Type u) (S : Sampling Ω) (label : Ω → HamiltonPoint (n+2)),
      Admits (quaternionRule n S label)
  | .octonionic => ∃ (Ω : Type u) (S : Sampling Ω) (label : Ω → FanoPoint),
      Admits (octonionRule S label)

theorem only_complex (test : Nat → Prop) (c : Candidate) :
    Search.{u} test c ↔ ∃ m, c=.complex m ∧ test m := by
  constructor
  · cases c with
    | real n =>
      rintro ⟨_,S,l,h⟩
      exact False.elim (real_empty n _ (by omega) S l h)
    | complex m => exact fun h => ⟨m,rfl,h⟩
    | quaternionic n =>
      rintro ⟨_,S,l,h⟩
      exact False.elim (quaternion_empty n S l h)
    | octonionic =>
      rintro ⟨_,S,l,h⟩
      exact False.elim (octonion_empty S l h)
  · rintro ⟨m,rfl,h⟩
    exact h

def Normalized (m : Nat) := ∃ u v : Vec m, Joint u v
def Balanced (m : Nat) := ∃ u v : Vec m, BalancedDual u v
def Observed (sign : Bool) (m : Nat) :=
  Balanced m ∧ ∃ y : NativeSelection.ChartPoint sign m, Distinguishes (ReadsOne y)

theorem normalized_selection (c : Candidate) :
    Search.{u} Normalized c ↔ c=.complex 2 := by
  rw [only_complex]
  constructor
  · rintro ⟨m,rfl,h⟩
    exact congrArg Candidate.complex ((NativeSelection.joint_iff_two m).mp h)
  · rintro rfl
    exact ⟨2,rfl,(NativeSelection.joint_iff_two 2).mpr rfl⟩

theorem balanced_selection (c : Candidate) :
    Search.{u} Balanced c ↔ c=.complex 0 ∨ c=.complex 2 := by
  rw [only_complex]
  constructor
  · rintro ⟨m,rfl,h⟩
    exact ((dual_search m).mp h).imp (congrArg Candidate.complex) (congrArg Candidate.complex)
  · rintro (rfl|rfl)
    · exact ⟨0,rfl,(dual_search _).mpr (Or.inl rfl)⟩
    · exact ⟨2,rfl,(dual_search _).mpr (Or.inr rfl)⟩

theorem observable_selection (sign : Bool) (c : Candidate) :
    Search.{u} (Observed sign) c ↔ c=.complex 2 := by
  rw [only_complex]
  constructor
  · rintro ⟨m,rfl,h⟩
    exact congrArg Candidate.complex ((selection_by_one_test sign m).mp h)
  · rintro rfl
    exact ⟨2,rfl,(selection_by_one_test sign 2).mpr rfl⟩

/-- The equivalence concerns the admitted family and dimension.
A particular unnormalized pair need not itself be a unit frame. -/
theorem same_survivors (sign : Bool) (c : Candidate) :
    Search.{u} Normalized c ↔ Search.{u} (Observed sign) c :=
  (normalized_selection c).trans (observable_selection sign c).symm

end Concise.NativeFourFamilySearch
