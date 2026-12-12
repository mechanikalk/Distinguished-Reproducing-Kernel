import NativeCompleteArchive

/-! The three noncomplex exclusions use the stored sampling witnesses.
The complex implication uses the stored first-round proof. Its converse
is read from the reverse proof and evaluated on the explicit two-axis pair. -/
set_option genInjectivity false
set_option maxHeartbeats 2000000
namespace Concise.NativeArchiveSearch
open NativeClosureProof NativeIncidenceClaims NativeClaimRecovery
open NativeIncidenceArchive (meaning)
open NativeCompleteArchive (Registers Archive)
open NativeJointSigned (Input)
open NativeProbeMembership (Stored reduce_from_stored)
open NativeFourFamilySearch (Candidate Search)
open NativeSelection (Vec Joint anchor transverse selected_axis)
open NativeRelationSelection (Relation orthogonal First Stable Accepts Repeats)
universe u
variable {I : Type} {sign : Bool} {a : Input sign (Registers I)}

def Recovers (m : Nat) : Prop :=
  ∃ (u v : Vec m) (P : Relation m), Recoverable theory (holds u v P)

theorem from_first (h : Archive a) {m : Nat} {u v : Vec m} {P : Relation m}
    (hf : First u v P) : m=2 :=
  (meaning (h.1 .first) two).mp (by decide) _ (valid u v P) ((first_iff u v P).mpr hf)

theorem from_reverse (h : Archive a) :
    Stable anchor (transverse 1) orthogonal := by
  have hj : Joint anchor (transverse 1) :=
    fun sign => selected_axis sign 1 NativeCompletedPointGeometry.one_phase_unit
  have hc (i : Nat) (hi : i<30) := (meaning (h.1 .reverse) i).mp (List.mem_range.mpr hi)
    _ (valid anchor (transverse 1) orthogonal) ((reverse_iff _ _ _).mpr ⟨hj,rfl⟩)
  exact ⟨⟨hc matching (by decide),hc marked (by decide)⟩,hc repeats (by decide)⟩

theorem recovers_iff (h : Archive a) (m : Nat) : Recovers m ↔ m=2 := by
  constructor
  · rintro ⟨u,v,P,hr⟩
    exact from_first h (forced_inputs (supported hr).2).1
  · rintro rfl
    exact ⟨_,_,_,(geometric_iff _ _ _).mpr (from_reverse h)⟩

theorem reduce (h : Archive a) (hs : ∀ n, Stored a n)
    (test : Nat → Prop) (ht : ∀ m, test m ↔ m=2) (c : Candidate) :
    Search.{u} test c ↔ c=.complex 2 := by
  have he : ∀ m, test m ↔ Recovers m := fun m => (ht m).trans (recovers_iff h m).symm
  rw [reduce_from_stored a hs]
  constructor
  · rintro ⟨m,rfl,hm⟩
    exact congrArg Candidate.complex ((recovers_iff h _).mp ((he m).mp hm))
  · rintro rfl
    exact ⟨2,rfl,(he 2).mpr ((recovers_iff h _).mpr rfl)⟩

theorem selection (h : Archive a) (hs : ∀ n, Stored a n) (c : Candidate) :
    (Search.{u} Accepts c ↔ c=.complex 2) ∧
    (Search.{u} Repeats c ↔ c=.complex 2) ∧
    (Search.{u} Recovers c ↔ c=.complex 2) := by
  have he : ∀ m, Accepts m ↔ m=2 := by
    intro m
    constructor
    · rintro ⟨u,v,P,hf⟩
      exact from_first h hf
    · rintro rfl
      exact ⟨_,_,_,(from_reverse h).1⟩
  have hr : ∀ m, Repeats m ↔ m=2 := by
    intro m
    constructor
    · rintro ⟨u,v,P,hf⟩
      exact from_first h hf.1
    · rintro rfl
      exact ⟨_,_,_,from_reverse h⟩
  exact ⟨reduce h hs _ he c,reduce h hs _ hr c,reduce h hs _ (recovers_iff h) c⟩

end Concise.NativeArchiveSearch
