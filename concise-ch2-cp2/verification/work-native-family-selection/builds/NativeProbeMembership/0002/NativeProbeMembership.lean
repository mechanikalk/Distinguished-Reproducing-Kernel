import NativeProbeChecker
import NativeAdmittedInputs

/-! The original six proof pairs and the probe certificates coexist in
one generated input. There is a single shared proof numeral and one
problem numeral per degree. The checker reads actual output sections. -/
noncomputable section
set_option genInjectivity false
set_option maxRecDepth 8000
set_option maxHeartbeats 2200000
namespace Concise.NativeProbeMembership
open NativeProbeChecker
open NativeCompletedScalarAlgebra
open NativeJointSigned (Input Family content orbit successor seed)
open NativeSignedMembership (SixIndex SixAt CarriesSix sixPacket naturalSection
  natural_injective scalarSection Event sourceView)
open NativeFourFamilySearch (Search Candidate)
universe u
variable {I : Type} {sign : Bool}

def payload (q : Nat) : Nat → Scalar
  | 0 => q
  | n+1 => problemCode n

def prepare (s : Input sign I) (q : Nat) : Input sign (SixIndex I) :=
  sixPacket s (payload q)

def Stored (s : Input sign (SixIndex I)) (n : Nat) : Prop :=
  ∃ p q, content s (.inr (n+3))=naturalSection sign p ∧
    content s (.inr 2)=naturalSection sign q ∧ p=problemCode n ∧ raw p q=true

theorem stored_iff (s : Input sign (SixIndex I)) (n q : Nat)
    (hp : content s (.inr (n+3))=naturalSection sign (problemCode n))
    (hq : content s (.inr 2)=naturalSection sign q) :
    Stored s n ↔ raw (problemCode n) q=true := by
  constructor
  · rintro ⟨p,r,h₁,h₂,_,h⟩
    rw [natural_injective (hp.symm.trans h₁),natural_injective (hq.symm.trans h₂)]
    exact h
  · exact fun h => ⟨_,_,hp,hq,rfl,h⟩

theorem stored_meaning (s : Input sign (SixIndex I)) (n : Nat)
    (hs : Stored s n) : Meaning.{u} (problem n) := by
  obtain ⟨p,q,_,_,hp,h⟩ := hs
  rw [hp] at h
  exact sound_at _ q h

theorem all_at (f : Family (SixIndex I)) (hf : CarriesSix f)
    (s : Input sign I) (t q : Nat) :
    let a := orbit (prepare s q) t
    Event f a (successor a) ∧ SixAt a ∧ sourceView (sourceView a)=orbit s t ∧
    (∀ i, content a (.inl (.inl i))=content (orbit s t) i) ∧
    ∀ n, Stored a n ↔ raw (problemCode n) q=true := by
  have hh := hf.2 sign s (payload q) t
  exact ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.1,fun n =>
    stored_iff _ n q (hh.2.2.2.2 (n+1)) (hh.2.2.2.2 0)⟩

theorem tamper_detected (f : Family (SixIndex I)) (hf : CarriesSix f)
    (s : Input sign I) (t n : Nat) :
    let bad := NativeUniquePairCodecs.Tokens.encode evidenceWire (0,270,28,2,180)
    ¬ Stored (orbit (prepare s bad) t) n := by
  intro bad h
  have hh := ((all_at f hf s t bad).2.2.2.2 n).mp h
  exact Bool.noConfusion ((error_rejected n).symm.trans hh)

/-- Extract the three failures directly from the stored tests. The
complex survivor set is left as a parameter of the search. -/
theorem reduce_from_stored (s : Input sign (SixIndex I)) (hs : ∀ n, Stored s n)
    (test : Nat → Prop) (c : Candidate) :
    Search.{u} test c ↔ ∃ m, c=.complex m ∧ test m := by
  constructor
  · cases c with
    | real n =>
      rintro ⟨_,S,l,h⟩
      exact False.elim (real_failure (stored_meaning s n (hs n)) n S l h)
    | quaternionic n =>
      rintro ⟨_,S,l,h⟩
      exact False.elim (hamilton_failure (stored_meaning s 0 (hs 0)) n S l h)
    | octonionic =>
      rintro ⟨_,S,l,h⟩
      exact False.elim (fano_failure (stored_meaning s 0 (hs 0)) S l h)
    | complex m => exact fun h => ⟨m,rfl,h⟩
  · rintro ⟨m,rfl,h⟩
    exact h

/-- One checked pair indexed by degree n+2 excludes the corresponding
real profile and both compact cubic profiles. -/
theorem excludes_at (s : Input sign (SixIndex I)) (n : Nat) (hs : Stored s n)
    (test : Nat → Prop) :
    ¬Search.{u} test (.real n) ∧
    (∀ d, ¬Search.{u} test (.quaternionic d)) ∧
    ¬Search.{u} test .octonionic := by
  have h := stored_meaning.{u} s n hs
  exact ⟨fun ⟨_,S,l,ha⟩ => real_failure h n S l ha,
    fun d ⟨_,S,l,ha⟩ => hamilton_failure h d S l ha,
    fun ⟨_,S,l,ha⟩ => fano_failure h S l ha⟩

end Concise.NativeProbeMembership
