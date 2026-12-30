import RHSmall

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

/-- The constant row and the diagonal at the unit suffice for the general
    recording lemma, which includes persistence in every fixed state. -/
theorem small_ready : pure_record_ready SmallK smallE :=
  ⟨smallO,fun y h => small_origin y ((small_links smallO y).mpr h),
    small_row,smallO,.inl ⟨True.intro,rfl⟩⟩

/-- Interchange the two nonzero inputs, keeping output names fixed.
    In particular the two faces now disagree at the marked diagonal. -/
def smallSwap (x : SmallName) : SmallName :=
  Sum.casesOn (motive := fun _ => SmallName) x
    (fun b => Bool.casesOn (motive := fun _ => SmallName) b smallO smallF) (fun _ => smallE)

def SmallC (x y z : SmallName) : Prop := SmallK (smallSwap x) (smallSwap y) z

theorem small_opposite :
    Origin (Links SmallC) smallO ∧ ConstantRow SmallC smallO smallE ∧
    ¬ Links SmallC smallE smallE ∧ Links SmallK smallE smallE := by
  have no : ¬ ∃ w, ConstantRow SmallC smallE w := by
    rintro ⟨w,row⟩
    have eq := (small_bit (row smallF)).mp True.intro
    exact (small_bit (row smallE)).mpr eq
  have reject : ∀ {x y}, SmallC x y smallE → ¬ KernelEdges SmallC x y := by
    rintro x y label ⟨z,w,hit,row⟩
    rcases hit with ⟨p,rfl⟩|⟨_,rfl⟩
    · have eq := (small_bit label).mp p
      have test : SmallQ smallE smallE := True.intro
      rw [eq] at test
      exact test
    exact no ⟨w,row⟩
  have row : ConstantRow SmallC smallO smallE := fun _ => small_row _
  have col : ∀ x, SmallC x smallO smallE := by
    intro x
    apply Or.inr
    refine ⟨?_,rfl⟩
    show ¬ SmallQ (smallSwap x) smallO
    rcases small_cases (smallSwap x) with h|h|h <;> rw [h] <;> exact fun p => p
  have ee : SmallC smallE smallE smallE := .inr ⟨fun p => p,rfl⟩
  exact ⟨fun x h => h.elim (reject (row x)) (reject (col x)),row,
    fun h => h.elim (reject ee) (reject ee),(small_links _ _).mp True.intro⟩

theorem small_face_ready : pure_record_ready SmallC smallE :=
  ⟨smallO,small_opposite.1,small_opposite.2.1,smallE,.inr ⟨fun p => p,rfl⟩⟩

/-- Full recording and readback for any proved statement on these two
    distinct tables, including every finite chain of recordings. -/
theorem small_member_rule (Z : Prop) : Z ↔ hs_member SmallC SmallK Z := by
  refine ⟨?_,hs_member_read⟩
  intro z
  refine ⟨pure_record_write small_face_ready (pure_record_write small_ready z),?_⟩
  intro T chain
  have t : T := chain (fun P => P) z (fun _ => pure_record_write small_face_ready)
    (fun _ => pure_record_write small_ready)
  obtain ⟨_,_,c,uc,_⟩ := pure_record_write small_face_ready t
  obtain ⟨_,_,k,uk,_⟩ := pure_record_write small_ready t
  exact ⟨c.2.mpr uc,k.2.mpr uk⟩

/-- Both origins, both constant rows, opposite contacts at the unit, and
    the recorded reading test are compatible with failure of the datum. -/
theorem small_recorded :
    hs_member SmallC SmallK
      (Origin (Links SmallC) smallO ∧ Origin (Links SmallK) smallO ∧
       ConstantRow SmallC smallO smallE ∧ ConstantRow SmallK smallO smallE ∧
       ¬ Links SmallC smallE smallE ∧ Links SmallK smallE smallE ∧
       Equivalent SmallQ (Links SmallK) ∧
       ∀ o, Origin SmallQ o → ProbeLaws SmallQ smallE o SmallC SmallK) ∧
    ¬ Concise.ContactInput.datum SmallQ := by
  obtain ⟨c,row,neg,pos⟩ := small_opposite
  exact ⟨(small_member_rule _).mp ⟨c,fun y h => small_origin y ((small_links _ _).mpr h),
    row,small_row,neg,pos,small_links,small_reads (fun x y => small_total (smallSwap x) (smallSwap y))⟩,
    small_no_datum⟩

#print axioms small_ready
#print axioms smallSwap
#print axioms SmallC
#print axioms small_opposite
#print axioms small_face_ready
#print axioms small_member_rule
#print axioms small_recorded
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
