import NativeBookHistory
import NativeKernelRecovery
import NativeScalarSymmetry
import NativeReportControls
import NativeProjectiveArea
import NativeFrameRecovery

/-! The unmarked chart test, point-valued dynamics and the reverse
reconstruction on every history. The second output reads the moved
frame, even when the two kernels have different values. -/
set_option genInjectivity false
set_option maxHeartbeats 2500000
namespace Concise.NativeIncidenceDiagram
open NativeRelationSelection (orthogonal)
open NativeIncidenceClaims (fullBits)
open NativeDirectUpdate (Fixed)
variable {X I : Type} {Q : X → X → Prop} {m : Nat}

def ReturnsGeometry (Q : X → X → Prop) (s : PointState X I) (k j : X → X → X) : Prop :=
  Recovered k=Q ∧ (∀ e, Axis k e ↔ e=s.e) ∧ (∀ f, OtherAxis k j f ↔ f=s.f) ∧
  (∀ x y, Motion k j x y ↔ Turn Q s.e s.f x y) ∧
  (∀ sign x y z, Output k j sign x y z ↔ SignedVolume Q s.e s.f sign x y z) ∧
  Report (Recovered k) fullBits ∧ ∀ b, Report (Recovered k) b → ∀ i, b i=fullBits i

variable (l : Relabel (@orthogonal 2) Q)

theorem returned_at (s : PointState X I) (h : Ready Q s) (n : Nat) :
    let p := orbit l s h
    ∃ k j, Step Q true (p n) k (p (n+1)) ∧ Step Q true (p (n+1)) j (p (n+2)) ∧
      ReturnsGeometry Q (p n) k j := by
  intro p
  obtain ⟨k,hk,_⟩ := orbit_step l s h n true
  obtain ⟨j,hj,hr⟩ := orbit_step l s h (n+1) true
  obtain ⟨he,ha,hb,ht,ho⟩ := recover_pair l hk hj.1 hr
  refine ⟨k,j,hk,hj,he,ha,hb,ht,ho,?_,?_⟩
  · rw [he]
    exact (realization l).mpr ⟨rfl,fun _ => rfl⟩
  · rw [he]
    exact fun _ hg => ((realization l).mp hg).2

/-- This statement has no frame, kernels, scalar or chosen transition
as input. It requires a chart realization and a shape-consistent
unseeded report. Arbitrary old registers can be present. -/
theorem bootstrap (r : Relabel (@orthogonal m) Q)
    (hs : ∃ b, Fixed b ∧ ReadsShape Q b) (cells : I → X → X) :
    m=2 ∧ (∀ b, Report Q b ↔ ∀ i, b i=fullBits i) ∧
    ∃ (l : Relabel (@orthogonal 2) Q) (s : PointState X I), s.cell=cells ∧
      ∃ h : Ready Q s, ∃ u, Book.Extension Q s u ∧
      (∀ v, Book.Extension Q s v → SameState v u) ∧
      ∃ hu : Ready Q u, ∀ n,
        let p := orbit l u hu
        SameState (Book.project (p n)) (orbit l s h n) ∧
        Book.Realizes l (p n) ∧
        SameState (p (n+4)) (p n) ∧
        ¬ SameState (p (n+1)) (p n) ∧ ¬ SameState (p (n+2)) (p n) ∧
        ¬ SameState (p (n+3)) (p n) ∧
        (∀ sign, ∃ k, Step Q sign (p n) k (p (n+1)) ∧ Readout Q (p n).e (p n).f sign k) ∧
        ∃ k j, Step Q true (p n) k (p (n+1)) ∧ Step Q true (p (n+1)) j (p (n+2)) ∧
          ReturnsGeometry Q (p n) k j := by
  have hm := (size_of_shape r).mp hs
  subst m
  obtain ⟨a,b,hf,_⟩ := r.witness.mp witness_two
  let s : PointState X I := ⟨a,b,cells⟩
  have h : Ready Q s := hf
  obtain ⟨u,ext,huq,hu,hh⟩ := Book.history r s h
  refine ⟨rfl,fun c => (realization r).trans (and_iff_right rfl),r,s,rfl,h,u,ext,huq,hu,?_⟩
  intro n
  obtain ⟨hp,ha,hk⟩ := hh n
  obtain ⟨hn,hn',hn''⟩ := orbit_short r u hu n
  exact ⟨hp,ha,orbit_four r u hu n,hn,hn',hn'',hk,returned_at r u hu n⟩

#print axioms returned_at
#print axioms bootstrap
end Concise.NativeIncidenceDiagram
