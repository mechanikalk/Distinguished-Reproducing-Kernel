import NativeFiveReadings

/-! What the finite calculation does and does not say about a chart.
Five readings select a dimension. Reading two more entries recovers
the entire interpretation for the same pair and relation. -/
set_option genInjectivity false
set_option maxHeartbeats 2500000
namespace Concise.NativeConstructiveBridge
open NativeIncidenceClaims NativeFiveReadings
open NativeGeometricClaims (Represents)
open NativeRelationSelection (Relation orthogonal Stable returned)
open NativeSelection (Vec anchor transverse Joint selected_axis overlap)
open NativeIncidence (line)
open NativeDirectUpdate (Fixed)
open NativeFourFamilySearch (Candidate Search)
open NativeProbeMembership (Stored)
universe u
variable {m : Nat} {u v : Vec m} {P : Relation m} {b : Nat → Bool}

theorem same_step (b : Nat → Bool) (i : Nat) :
    NativeDirectUpdate.step b i=NativeGateUpdate.update theory [] b i := rfl

theorem same_fixed (b : Nat → Bool) :
    Fixed b ↔ ∀ i, NativeGateUpdate.update theory [] b i=b i := Iff.rfl

def Five (b : Nat → Bool) (u v : Vec m) :=
  Reads b m (fun t => orthogonal (line u v t) u) 1

def Seven (b : Nat → Bool) (u v : Vec m) (P : Relation m) :=
  Five b u v ∧ (b matching=true ↔ holds u v P matching) ∧
    (b repeats=true ↔ holds u v P repeats)

theorem five_iff :
    (Fixed b ∧ Five b u v) ↔
    ((∀ i, b i=fullBits i) ∧ m=2 ∧ ∀ s, orthogonal (line u v s) u) :=
  classification

theorem stable (hf : Fixed b) (hr : Seven b u v P) : Stable u v P := by
  have h := five_iff.mp ⟨hf,hr.1⟩
  have hm : ∀ x y, returned u v P x y ↔ orthogonal x y := hr.2.1.mp (h.1 matching)
  exact ⟨⟨hm,(hm _ _).mpr (h.2.2 1)⟩,hr.2.2.mp (h.1 repeats)⟩

theorem seven_iff (hf : Fixed b) : Seven b u v P ↔ Represents u v P b := by
  constructor
  · intro hr
    have ha := (five_iff.mp ⟨hf,hr.1⟩).1
    have ht := NativeGeometricClaims.full_represents (stable hf hr)
    exact fun i => (Iff.of_eq (congrArg (fun x => x=true) (ha i))).trans (ht i)
  · exact fun h => ⟨⟨h 11,h 12,h 15,h 25,h 3⟩,h 0,h 2⟩

/-- Each extra reading matters even with the five readings and the exact
fixed point. Matching alone can leave the original anchor nonunit.
Repetition alone allows an empty entering relation. -/
theorem controls :
    ∃ (u v : Vec 2) (P Q : Relation 2),
      Fixed fullBits ∧ Five fullBits u v ∧ overlap u u≠1 ∧
      holds u v P matching ∧ ¬ holds u v P repeats ∧
      holds u v Q repeats ∧ ¬ holds u v Q matching := by
  obtain ⟨u,v,P,hf,hn⟩ := NativeRelationSelection.without_repetition
  have hl : ∀ t, orthogonal (line u v t) u :=
    (exact_closure .first lineZero).mp (by decide) _
      (valid u v P) ((first_iff _ _ _).mpr hf)
  have h₅ : Fixed fullBits ∧ Five fullBits u v :=
    five_iff.mpr ⟨fun _ => rfl,rfl,hl⟩
  refine ⟨u,v,P,fun _ _ => False,h₅.1,h₅.2,hn,hf.1,?_,fun _ _ => Iff.rfl,?_⟩
  · intro h
    exact hn ((exact_closure .stable unit).mp (by decide) _
      (valid u v P) ((stable_iff _ _ _).mpr ⟨hf,h⟩))
  · intro h
    exact (h _ _).mpr (hl 1)

def Accepts (m : Nat) : Prop :=
  ∃ (u v : Vec m) (b : Nat → Bool), Fixed b ∧ Five b u v

theorem dimension (m : Nat) : Accepts m ↔ m=2 := by
  constructor
  · rintro ⟨u,v,b,h⟩
    exact (five_iff.mp h).2.1
  · rintro rfl
    have hj : Joint anchor (transverse 1) :=
      fun sign => selected_axis sign 1 NativeCompletedPointGeometry.one_phase_unit
    refine ⟨anchor,transverse 1,fullBits,five_iff.mpr ⟨fun _ => rfl,rfl,?_⟩⟩
    exact (exact_closure .reverse lineZero).mp (by decide) _
      (valid anchor (transverse 1) orthogonal) ((reverse_iff _ _ _).mpr ⟨hj,rfl⟩)

theorem selection {I : Type} {sign : Bool}
    (a : NativeJointSigned.Input sign (NativeSignedMembership.SixIndex I))
    (hs : ∀ n, Stored a n) (c : Candidate) :
    Search.{u} Accepts c ↔ c=.complex 2 := by
  rw [NativeProbeMembership.reduce_from_stored a hs]
  constructor
  · rintro ⟨m,rfl,hm⟩
    exact congrArg Candidate.complex ((dimension m).mp hm)
  · rintro rfl
    exact ⟨2,rfl,(dimension 2).mpr rfl⟩

#print axioms same_step
#print axioms five_iff
#print axioms seven_iff
#print axioms selection
end Concise.NativeConstructiveBridge
