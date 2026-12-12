import NativeUnmarkedSelection

/-! Each of the four report addresses is necessary when testing the
given compact charts in variable dimension. This is inclusion minimality
inside the specified list of readings. -/
set_option genInjectivity false
set_option maxHeartbeats 2400000
namespace Concise.NativeIncidenceDiagram.ReportControls
open NativeRelationSelection (orthogonal)
open NativeDirectUpdate (Fixed)
open NativeIndependentChecks
variable {X : Type} {Q : X → X → Prop} {b : Nat → Bool}

/-- The parallelogram in a reflection already needs a nonradial pair. -/
theorem no_fork_no_witness (h : ¬ Fork Q) : ¬ Witness Q := by
  rintro ⟨e,_,hf,_⟩
  obtain ⟨_,hr,_⟩ := hf.1
  obtain ⟨z,_,hn,_⟩ := hr.2
  have he : e≠z := fun he => hn (.inl he)
  exact hn (.inr (fun ⟨w,hw,hz⟩ => h ⟨e,z,w,he,hw,hz⟩))

theorem no_witness {m : Nat} (hm : m<2) : ¬ Witness (@orthogonal m) :=
  no_fork_no_witness (fun h => Nat.not_le_of_lt hm ((fork_iff m).mp h))

def slots : List Nat := [11,12,15,3]

def Reading (Q : X → X → Prop) : Nat → Prop
  | 11 => Edge Q
  | 12 => Edge Q → Fork Q
  | 15 => ¬ Box Q
  | 3 => Witness Q
  | _ => False

def Agrees (xs : List Nat) (Q : X → X → Prop) (b : Nat → Bool) :=
  ∀ j, j ∈ xs → (b j=true ↔ Reading Q j)

theorem report_iff :
    Report Q b ↔ Fixed b ∧ Agrees slots Q b := by
  constructor
  · rintro ⟨hf,⟨he,hn,hb⟩,hw⟩
    refine ⟨hf,?_⟩
    intro j hj
    simp only [slots,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl
    · exact he
    · exact hn
    · exact hb
    · exact hw
  · rintro ⟨hf,h⟩
    exact ⟨hf,⟨h 11 (by decide),h 12 (by decide),h 15 (by decide)⟩,h 3 (by decide)⟩

def Miss (i m : Nat) (b : Nat → Bool) :=
  Fixed b ∧ ∀ j, j ∈ slots → ((b j=true ↔ Reading (@orthogonal m) j) ↔ j≠i)

theorem controls :
    Miss 11 1 withoutA ∧ Miss 12 0 withoutA ∧ Miss 15 1 withoutB ∧ Miss 3 2 withoutC := by
  have h₀ : ¬ Witness (@orthogonal 0) := no_witness (by decide)
  have h₁ : ¬ Witness (@orthogonal 1) := no_witness (by decide)
  refine ⟨⟨fixedA,?_⟩,⟨fixedA,?_⟩,⟨fixedB,?_⟩,⟨fixedC,?_⟩⟩
  all_goals simp [slots,or_imp,forall_and,Reading,edge_iff,fork_iff,box_iff,h₀,h₁,witness_two]
  all_goals decide

theorem independent (i : Nat) (hi : i ∈ slots) : ∃ m b, Miss i m b := by
  simp only [slots,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl
  · exact ⟨_,_,controls.1⟩
  · exact ⟨_,_,controls.2.1⟩
  · exact ⟨_,_,controls.2.2.1⟩
  · exact ⟨_,_,controls.2.2.2⟩

def Determines (xs : List Nat) : Prop :=
  ∀ (m : Nat) (c : Nat → Bool), Fixed c → Agrees xs (@orthogonal m) c →
    Report (@orthogonal m) c

theorem minimal (xs : List Nat) (hsub : ∀ i, i ∈ xs → i ∈ slots) :
    Determines xs ↔ ∀ i, i ∈ slots → i ∈ xs := by
  constructor
  · intro hd i hi
    obtain ⟨m,c,hc,h⟩ := independent i hi
    by_cases hx : i ∈ xs
    · exact hx
    · have ha : Agrees xs (@orthogonal m) c :=
        fun j hj => (h j (hsub j hj)).mpr (fun he => hx (he ▸ hj))
      have hr := (report_iff.mp (hd m c hc ha)).2 i hi
      exact False.elim (((h i hi).mp hr) rfl)
  · intro hall m c hc ha
    exact report_iff.mpr ⟨hc,fun j hj => ha j (hall j hj)⟩

#print axioms no_fork_no_witness
#print axioms controls
#print axioms minimal
end Concise.NativeIncidenceDiagram.ReportControls
