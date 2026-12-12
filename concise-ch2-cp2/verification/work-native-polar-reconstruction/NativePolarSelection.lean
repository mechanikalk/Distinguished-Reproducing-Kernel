import NativePolarReturn

/-! Use the earlier four-family reduction with the new intrinsic test
on the complex branch. The comparison family search already quantifies
over all common samplers. The geometric branch requires no stored probes. -/
set_option genInjectivity false
set_option maxHeartbeats 2200000
namespace Concise.NativeIncidenceDiagram
open NativeRelationSelection (orthogonal zeroSet)
open NativeFourFamilySearch (Candidate Search)
open NativeJointSigned (Family Input successor)
open NativeIncidenceClaims (fullBits)
universe u

def HasReturn (m : Nat) :=
  ∃ k j, Recognizes k j ∧ Incidence k=(@orthogonal m)

theorem return_dimension (m : Nat) : HasReturn m ↔ m=2 :=
  (return_iff _).symm.trans (compatible_size (identityRelabel _))

theorem return_selection (c : Candidate) : Search.{u} HasReturn c ↔ c=.complex 2 := by
  rw [NativeFourFamilySearch.only_complex]
  constructor
  · rintro ⟨m,rfl,hm⟩
    exact congrArg Candidate.complex ((return_dimension m).mp hm)
  · rintro rfl
    exact ⟨_,rfl,(return_dimension _).mpr rfl⟩

theorem mixed_witness (s t : Bool) :
    ∃ k j, Recognizes k j ∧ Incidence k=(@orthogonal 2) ∧
      (Negative k ↔ s=false) ∧ (Negative j ↔ t=false) := by
  have h := (compatible_iff _).mpr ⟨identityRelabel (@orthogonal 2)⟩
  obtain ⟨_,_,_,hp⟩ := h.start (fun (_ : Unit) x => x) s t
  obtain ⟨ha,hb,_,hc,hd,_⟩ := hp.observed
  exact ⟨_,_,ha,hb,hc,hd⟩

/-- Link to the existing admitted-input family on both branches.
The initial admission predicate is retained in this comparison. -/
theorem family_return {I : Type} (f : Family I) (hf : Equations f)
    {s : Bool} (a : Input s I) :
    let k := encodeKernel a (f.1 s)
    let j := encodeKernel (successor a) (f.1 s)
    Recognizes k j ∧ Incidence k=zeroSet f ∧ Incidence j=zeroSet f ∧
      ∃ p, Runs k j (encodeState a).cell (zeroSet f) fullBits s s p := by
  intro k j
  have hk := (returns_step f hf a).1
  have hj := (returns_step f hf (successor a)).1
  have l : Relabel (@orthogonal 2) (zeroSet f) :=
    (returns_zero f hf).symm ▸ identityRelabel _
  have hd : Fits k j (encodeState a).cell
      ⟨2,zeroSet f,fullBits,(encodeState a).e,(encodeState a).f,s,s⟩ :=
    ⟨⟨l⟩,(realization l).mpr ⟨rfl,fun _ => rfl⟩,_,_,hk,hj⟩
  exact ⟨(recognizes_iff _ _).mpr (observed_pair l hk hj),
    (returns_step f hf a).2.2.1,(returns_step f hf (successor a)).2.2.1,run_of_fits hd⟩

#print axioms return_dimension
#print axioms return_selection
#print axioms mixed_witness
#print axioms family_return
end Concise.NativeIncidenceDiagram
