import NativePositiveSaturate

/-! Translate rule tables and questions to the single recovered gate.
Each argument occurs once, including in negation. The spare wire in
the construction of the unit can have either value. -/
set_option genInjectivity false
set_option maxHeartbeats 2400000
namespace Concise.NativeIncidenceDiagram.LocalBook
open NativeClosureProof (Rule Table Question Holds Valid Models Entails)
open ReplayRules (Truth)
variable {X : Type} {Q : X → X → Prop} {e f i o : X}

namespace Formula

def unit : Formula := .nand (.atom 0) (.nand (.atom 0) (.atom 0))
def flip (a : Formula) := a.nand unit
def both (a b : Formula) := (a.nand b).flip
def imply (a b : Formula) := a.nand b.flip

def wiresOn : List Nat → Formula
  | [] => unit
  | n::ns => (.atom n : Formula).both (wiresOn ns)

def instruction (r : Rule) := (wiresOn r.1).imply (.atom r.2)

def manual : Table → Formula
  | [] => unit
  | r::rs => (instruction r).both (manual rs)

def question (q : Question) := (wiresOn q.1).imply (wiresOn q.2)

def consequence (T : Table) (q : Question) := (manual T).imply (question q)

variable (v : Nat → Bool)

theorem eval_unit : unit.eval v=true := by
  change (!(v 0 && !(v 0 && v 0)))=true
  cases v 0 <;> rfl

theorem eval_flip (a : Formula) : a.flip.eval v = !(a.eval v) := by
  change (!(a.eval v && unit.eval v))=_
  rw [eval_unit]
  cases a.eval v <;> rfl

theorem eval_both (a b : Formula) :
    (a.both b).eval v=true ↔ a.eval v=true ∧ b.eval v=true := by
  unfold both
  rw [eval_flip]
  change (!(!(a.eval v && b.eval v)))=true ↔ _
  cases a.eval v <;> cases b.eval v <;> decide

theorem eval_imply (a b : Formula) :
    (a.imply b).eval v=true ↔ (a.eval v=true → b.eval v=true) := by
  change (!(a.eval v && b.flip.eval v))=true ↔ _
  rw [eval_flip]
  cases a.eval v <;> cases b.eval v <;> decide

theorem eval_wires (ns : List Nat) :
    (wiresOn ns).eval v=true ↔ Holds (Truth v) ns := by
  induction ns with
  | nil => exact ⟨(fun _ _ h => nomatch h),fun _ => eval_unit v⟩
  | cons n ns ih =>
    apply (eval_both v (.atom n) (wiresOn ns)).trans
    constructor
    · rintro ⟨a,b⟩ t ht
      cases ht with
      | head => exact a
      | tail _ hm => exact ih.mp b _ hm
    · exact fun h => ⟨h _ (.head _),ih.mpr (fun _ hm => h _ (.tail _ hm))⟩

theorem eval_instruction (r : Rule) :
    (instruction r).eval v=true ↔ Valid (Truth v) r := by
  apply (eval_imply v _ _).trans
  exact ⟨fun g h => g ((eval_wires v _).mpr h),fun g h => g ((eval_wires v _).mp h)⟩

theorem eval_manual (T : Table) : (manual T).eval v=true ↔ Models (Truth v) T := by
  induction T with
  | nil => exact ⟨(fun _ _ h => nomatch h),fun _ => eval_unit v⟩
  | cons r rs ih =>
    apply (eval_both v (instruction r) (manual rs)).trans
    constructor
    · rintro ⟨a,b⟩ t ht
      cases ht with
      | head => exact (eval_instruction v r).mp a
      | tail _ hm => exact ih.mp b _ hm
    · exact fun h => ⟨(eval_instruction v r).mpr (h _ (.head _)),
        ih.mpr (fun _ hm => h _ (.tail _ hm))⟩

theorem eval_question (q : Question) :
    (question q).eval v=true ↔ (Holds (Truth v) q.1 → Holds (Truth v) q.2) := by
  apply (eval_imply v _ _).trans
  exact ⟨fun g h => (eval_wires v _).mp (g ((eval_wires v _).mpr h)),
    fun g h => (eval_wires v _).mpr (g ((eval_wires v _).mp h))⟩

theorem eval_consequence (T : Table) (q : Question) :
    (Formula.consequence T q).eval v=true ↔
      (Models (Truth v) T → Holds (Truth v) q.1 → Holds (Truth v) q.2) := by
  apply (eval_imply v _ _).trans
  exact ⟨fun g h => (eval_question v _).mp (g ((eval_manual v _).mpr h)),
    fun g h => (eval_question v _).mpr (g ((eval_manual v _).mp h))⟩

end Formula

open Formula (manual question consequence instruction)

theorem proof_iff_check (T : Table) (q : Question) :
    Provable (Formula.consequence T q) ↔ ∃ p, LocalCheck.check T q p=true := by
  apply (proof_iff _).trans
  constructor
  · intro h
    rcases ReplayRules.proof_or_failure T q with success|⟨v,m,g,bad⟩
    · exact success
    · exact False.elim (bad ((Formula.eval_consequence v T q).mp (h v) m g))
  · rintro ⟨_,ok⟩ v
    exact (Formula.eval_consequence v T q).mpr (ReplayRules.valid ok _)

theorem Three.forced_check (h : Three Q e f i) (T : Table) (q : Question) :
    Forced Q e f (Formula.consequence T q) ↔ ∃ p, LocalCheck.check T q p=true :=
  (h.forced_iff _).trans (proof_iff_check T q)

theorem Three.forced_entails (h : Three Q e f i) (T : Table) (q : Question) :
    Forced Q e f (Formula.consequence T q) ↔ Entails T q :=
  (h.forced_check T q).trans (ReplayRules.check_iff T q)

theorem Three.countermodel (h : Three Q e f i) (T : Table) (q : Question) :
    (∃ p, LocalCheck.check T q p=true) ∨
    ∃ o w, NativeIncidencePlane.Origin Q o ∧ Pins Q e f w ∧
      (manual T).Draw Q e f w e ∧ (Formula.wiresOn q.1).Draw Q e f w e ∧
      (Formula.wiresOn q.2).Draw Q e f w o := by
  rcases ReplayRules.proof_or_failure T q with yes|⟨v,m,a,b⟩
  · exact .inl yes
  obtain ⟨o,ho⟩ := h.ground.2.reflection.origin
  have low : (Formula.wiresOn q.2).eval v=false := by
    cases hv : (Formula.wiresOn q.2).eval v with
    | false => rfl
    | true => exact False.elim (b ((Formula.eval_wires v _).mp hv))
  right
  refine ⟨o,_,ho,h.pins_signal ho v,(h.draw_signal ho _ v e).mpr ?_,
    (h.draw_signal ho _ v e).mpr ?_,(h.draw_signal ho _ v o).mpr ?_⟩
  · rw [(Formula.eval_manual v T).mpr m]; rfl
  · rw [(Formula.eval_wires v _).mpr a]; rfl
  · rw [low]; rfl

#print axioms Formula.eval_consequence
#print axioms proof_iff_check
#print axioms Three.forced_check
#print axioms Three.forced_entails
#print axioms Three.countermodel
end Concise.NativeIncidenceDiagram.LocalBook
