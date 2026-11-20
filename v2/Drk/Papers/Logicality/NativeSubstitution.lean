import Drk.Papers.Logicality.InternalEquationPacket

/-! Effective single-variable substitution, with its interpretation derived
from replacement of the corresponding native content section. The operation
retains the full kernel and frame, preserves exactly the selected admission
condition, and commutes with the actual reproductive successor. This supplies
syntax substitution and its native meaning, not arithmetic representability
of the code-level operation or a diagonal/self-reference theorem. -/

namespace Drk.Logicality.NativeEquations

def substitute (i : ℕ) (a : Term) : Term → Term
  | .zero => .zero
  | .var j => if j = i then a else .var j
  | .add b c => .add (substitute i a b) (substitute i a c)
  | .neg b => .neg (substitute i a b)

def substituteSentence (i : ℕ) (a : Term) (e : Sentence) : Sentence :=
  (substitute i a e.1, substitute i a e.2)

/-- Executable syntax substitution on codes, rejecting invalid syntax. -/
def substituteCode (i sentenceCode termCode : ℕ) : Option ℕ := do
  let e ← decodeSentence sentenceCode
  let a ← decodeTerm termCode
  return encodeSentence (substituteSentence i a e)

theorem substituteCode_encode (i : ℕ) (e : Sentence) (a : Term) :
    substituteCode i (encodeSentence e) (encodeTerm a) =
      some (encodeSentence (substituteSentence i a e)) := by
  simp [substituteCode, decode_encodeSentence, decode_encodeTerm]

noncomputable section

/-- The substituted section is calculated in the original state. All other
sections, the internal kernel and the entire carried frame are retained. -/
def instantiate {compact : Bool} (s : (datum compact).State) (i : ℕ) (a : Term) :
    (datum compact).State where
  kernelIn := s.kernelIn
  phase := s.phase
  direction := s.direction
  content := fun j => if j = i then denote s a else s.content j

theorem instantiate_admissible_iff {compact : Bool} (s : (datum compact).State)
    (i : ℕ) (a : Term) :
    (datum compact).Admissible (instantiate s i a) ↔ (datum compact).Admissible s := by
  rw [Datum.admissible_iff, Datum.admissible_iff]
  rfl

/-- The semantic substitution lemma is about actual native content, not an
independently supplied interpretation of atoms. -/
-- Review role: MAIN | Logicality.NativeEquations.denote_substitute
theorem denote_substitute {compact : Bool} (s : (datum compact).State)
    (i : ℕ) (a b : Term) :
    denote s (substitute i a b) = denote (instantiate s i a) b := by
  induction b with
  | zero => rfl
  | var j => by_cases h : j = i <;> simp [substitute, denote, instantiate, h]
  | add b c hb hc => simp only [substitute, denote, hb, hc]
  | neg b hb => simp only [substitute, denote, hb]

theorem holds_substitute {compact : Bool} (s : (datum compact).State)
    (i : ℕ) (a : Term) (e : Sentence) :
    Holds s (substituteSentence i a e) ↔ Holds (instantiate s i a) e := by
  unfold Holds substituteSentence
  rw [denote_substitute, denote_substitute]

/-- The replacement operation itself is compatible with the actual full state
update; no new transition law is installed in the datum. -/
theorem successor_instantiate {compact : Bool} (s : (datum compact).State)
    (i : ℕ) (a : Term) :
    (datum compact).successor (instantiate s i a) =
      instantiate ((datum compact).successor s) i a := by
  suffices hc : ((datum compact).successor (instantiate s i a)).content =
      (instantiate ((datum compact).successor s) i a).content by
    exact congrArg (fun c => Drk.FPL.GlobalReturnSuccessor.State.mk
      ((datum compact).successor s).kernelIn s.phase
      ((datum compact).successor s).direction c) hc
  funext j
  by_cases h : j = i
  · change sectionMap compact (Drk.FPL.GlobalReturnSuccessor.stateGenerator s)
      (if j = i then denote s a else s.content j) =
      (if j = i then denote ((datum compact).successor s) a else _)
    simp only [h, ite_true, denote_successor]
  · change sectionMap compact (Drk.FPL.GlobalReturnSuccessor.stateGenerator s)
      (if j = i then denote s a else s.content j) =
      (if j = i then denote ((datum compact).successor s) a else _)
    simp only [h, ite_false]
    rfl

/-- Normalization proofs are closed under effective substitution, by the
native adequacy theorem and exact preservation of selected admission. -/
theorem check_substitute (i : ℕ) (a : Term) (e : Sentence) (h : check e = true) :
    check (substituteSentence i a e) = true := by
  apply (check_iff_valid false _).mpr
  intro s hs
  exact (holds_substitute s i a e).mpr
    ((check_iff_valid false e).mp h _ ((instantiate_admissible_iff s i a).mpr hs))

theorem checkCode_substitute (i : ℕ) (a : Term) (e : Sentence)
    (h : checkCode (encodeSentence e) = true) :
    ∃ n, substituteCode i (encodeSentence e) (encodeTerm a) = some n ∧ checkCode n = true := by
  refine ⟨_, substituteCode_encode i e a, ?_⟩
  rw [checkCode_encodeSentence]
  exact check_substitute i a e ((checkCode_encodeSentence e) ▸ h)

end
end Drk.Logicality.NativeEquations
