import NativeDiagramRanks
import NativeFrameMotion
import NativeDiagramReport

/-! Selection directly from an unmarked incidence relation. Dimension
numbers occur only in the verification against the coordinate models. -/
set_option genInjectivity false
set_option maxHeartbeats 2500000
namespace Concise.NativeIncidenceDiagram
open NativeRelationSelection (orthogonal)
open NativeSelection (Vec generator)
open NativeDirectUpdate (Fixed)
open NativeIncidenceClaims (fullBits holds incident)
open NativeFourFamilySearch (Candidate Search)
open NativeProbeMembership (Stored)
variable {X : Type} {Q : X → X → Prop} {m : Nat} {b : Nat → Bool}
universe u

theorem plane_iff (m : Nat) : Plane (@orthogonal m) ↔ m=2 := by
  rw [Plane,fork_iff,box_iff]
  omega

theorem shape_iff (m : Nat) (b : Nat → Bool) :
    ReadsShape (@orthogonal m) b ↔
      ((b 11=true ↔ m≠0) ∧ (b 12=true ↔ m≠1) ∧ (b 15=true ↔ m≤2)) := by
  rw [ReadsShape,edge_iff,fork_iff,box_iff]
  rw [show ((m≠0 → 2≤m) ↔ m≠1) by omega,show (¬ 3≤m) ↔ m≤2 by omega]
  rfl

theorem observed_of_frame {e f : Vec 2} (h : Frame orthogonal e f) :
    Observed orthogonal e f :=
  (observed_iff (unique_motion h).1).mpr (frame_contact h)

theorem observed_meaning {e f : Vec 2} (h : Frame orthogonal e f) :
    Observed orthogonal e f ↔ holds e f orthogonal incident :=
  (observed_iff (unique_motion h).1).trans (contact_point _ _)

theorem witness_two : Witness (@orthogonal 2) :=
  ⟨_,_,frame_exists,observed_of_frame frame_exists⟩

/-- Any relabeling of the original incidence chart gives the same
dimension result. Neither the frame nor the motion is supplied. -/
theorem size_of_shape (r : Relabel (@orthogonal m) Q) :
    (∃ b, Fixed b ∧ ReadsShape Q b) ↔ m=2 :=
  (unmarked Q).trans (r.plane.symm.trans (plane_iff m))

theorem realization (r : Relabel (@orthogonal m) Q) :
    Report Q b ↔ m=2 ∧ ∀ i, b i=fullBits i := by
  constructor
  · intro h
    have hm := (size_of_shape r).mp ⟨_,h.1,h.2.1⟩
    subst m
    exact ⟨rfl,((complete_of_witness (r.witness.mp witness_two)).mp h).2⟩
  · rintro ⟨rfl,he⟩
    exact (complete_of_witness (r.witness.mp witness_two)).mpr
      ⟨r.plane.mp ((plane_iff _).mpr rfl),he⟩

def Accepts (m : Nat) := ∃ b, Fixed b ∧ ReadsShape (@orthogonal m) b
def Completes (m : Nat) := ∃ b, Report (@orthogonal m) b

def identityRelabel (Q : X → X → Prop) : Relabel Q Q :=
  ⟨id,fun h => h,fun x => ⟨x,rfl⟩,fun _ _ => Iff.rfl⟩

theorem accepts (m : Nat) : Accepts m ↔ m=2 :=
  size_of_shape (identityRelabel _)

theorem completes (m : Nat) : Completes m ↔ m=2 := by
  constructor
  · rintro ⟨_,h⟩
    exact (accepts m).mp ⟨_,h.1,h.2.1⟩
  · rintro rfl
    exact ⟨_,full_report.mpr ⟨(plane_iff _).mpr rfl,witness_two⟩⟩

theorem selection {I : Type} {sign : Bool}
    (s : NativeJointSigned.Input sign (NativeSignedMembership.SixIndex I))
    (hs : ∀ n, Stored s n) (c : Candidate) :
    (Search.{u} Accepts c ↔ c=.complex 2) ∧ (Search.{u} Completes c ↔ c=.complex 2) := by
  have reduce (test : Nat → Prop) (h : ∀ m, test m ↔ m=2) :
      Search.{u} test c ↔ c=.complex 2 := by
    rw [NativeProbeMembership.reduce_from_stored s hs]
    constructor
    · rintro ⟨m,rfl,hm⟩
      exact congrArg Candidate.complex ((h _).mp hm)
    · rintro rfl
      exact ⟨2,rfl,(h _).mpr rfl⟩
  exact ⟨reduce _ accepts,reduce _ completes⟩

/-- On every incidence-constructed frame the four reports suffice
to conclude the interpretation at all addresses. -/
theorem reports_all {e f : Vec 2} (h : Frame orthogonal e f) :
    Report orthogonal b ↔ Fixed b ∧ NativeGeometricClaims.Represents e f orthogonal b := by
  constructor
  · intro hr
    have he := ((complete_of_witness witness_two).mp hr).2
    refine ⟨hr.1,fun i => ?_⟩
    rw [he,NativeIncidenceClaims.full_true]
    exact ⟨frame_laws h i,fun hi => Nat.lt_of_not_ge (fun hn =>
      NativeIncidenceClaims.large_false hn hi)⟩
  · rintro ⟨hf,ha⟩
    have hs : ReadsShape (@orthogonal 2) b :=
      (shape_iff 2 b).mpr ⟨ha 11,ha 12,ha 15⟩
    exact ⟨hf,hs,⟨fun _ => witness_two,fun _ =>
      (ha incident).mpr ((observed_meaning h).mp (observed_of_frame h))⟩⟩

#print axioms selection
#print axioms reports_all
end Concise.NativeIncidenceDiagram
