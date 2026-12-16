import NativePositiveCompile

/-! Satisfying the table at a solution does not make each instruction
universally valid. An arbitrary wire can be lowered. Removing a rule
admits a point assignment where all its premises hold and its conclusion
fails, with every other instruction still satisfied. -/
set_option genInjectivity false
set_option maxHeartbeats 3000000
set_option maxRecDepth 9000
namespace Concise.NativeIncidenceDiagram.LocalBook
open NativeClosureProof (Table Rule Question Holds Models)
open NativeIncidencePlane (Origin)
open ReplayRules (Truth)
variable {X : Type} {Q : X → X → Prop} {e f i : X}
variable {T : Table} {r a : Rule} {j n : Nat}

def WithoutHead (n : Nat) : Table → Table
  | [] => []
  | a::as => if a.2=n then WithoutHead n as else a :: WithoutHead n as

def Missing (n j : Nat) : Bool := if j=n then false else true

def TestRule (r : Rule) : Question := (r.1,[r.2])

theorem without_head : a ∈ WithoutHead n T ↔ a ∈ T ∧ a.2≠n := by
  induction T with
  | nil =>
    constructor
    · intro h; cases h
    · rintro ⟨h,_⟩; cases h
  | cons b bs ih =>
    rw [WithoutHead]
    by_cases eq : b.2=n
    · rw [if_pos eq]
      apply ih.trans
      refine ⟨fun ⟨m,g⟩ => ⟨.tail _ m,g⟩,?_⟩
      rintro ⟨m,g⟩
      cases m with
      | head => exact False.elim (g eq)
      | tail _ k => exact ⟨k,g⟩
    · rw [if_neg eq]
      constructor
      · intro m
        cases m with
        | head => exact ⟨.head _,eq⟩
        | tail _ t =>
          obtain ⟨l,d⟩ := ih.mp t
          exact ⟨.tail _ l,d⟩
      · rintro ⟨m,g⟩
        cases m with
        | head => exact .head _
        | tail _ k => exact .tail _ (ih.mpr ⟨k,g⟩)

private theorem extended_lookup (hr : r ∈ extended) :
    LocalCheck.fetch extended r.2=some r := by
  unfold extended rules extra at hr
  repeat' (cases hr <;> first | rfl | rename_i hr)

theorem extended_single_head (hr : r ∈ extended) (ha : a ∈ extended)
    (eq : a.2=r.2) : a=r :=
  Option.some.inj ((extended_lookup ha).symm.trans (eq.symm ▸ extended_lookup hr))

theorem erase_exact (hr : r ∈ extended) :
    a ∈ WithoutHead r.2 extended ↔ a ∈ extended ∧ a≠r := by
  apply without_head.trans
  exact ⟨fun ⟨ha,ne⟩ => ⟨ha,fun eq => ne (congrArg Prod.snd eq)⟩,
    fun ⟨ha,ne⟩ => ⟨ha,fun eq => ne (extended_single_head hr ha eq)⟩⟩

theorem missing_iff : Truth (Missing n) j ↔ j≠n := by
  change (if j=n then false else true)=true ↔ _
  by_cases eq : j=n
  · rw [if_pos eq]
    exact ⟨fun g => False.elim (Bool.noConfusion g),fun g => False.elim (g eq)⟩
  · rw [if_neg eq]
    exact ⟨fun _ => eq,fun _ => rfl⟩

theorem missing_model (T : Table) (hn : r.2 ∉ r.1) :
    Models (Truth (Missing r.2)) (WithoutHead r.2 T) ∧
    Holds (Truth (Missing r.2)) (TestRule r).1 ∧ ¬ Holds (Truth (Missing r.2)) (TestRule r).2 := by
  refine ⟨fun _ ha _ => missing_iff.mpr (without_head.mp ha).2,?_,?_⟩
  · exact fun _ ha => missing_iff.mpr (fun eq => hn (eq ▸ ha))
  · exact fun yes => missing_iff.mp (yes r.2 (.head _)) rfl

theorem missing_rejects (T : Table) (hn : r.2 ∉ r.1) :
    ¬ ∃ p, LocalCheck.check (WithoutHead r.2 T) (TestRule r) p=true := by
  obtain ⟨models,on,off⟩ := missing_model T hn
  rintro ⟨_,proof⟩
  exact off (ReplayRules.valid proof _ models on)

theorem extended_dark :
    (Formula.manual extended).eval (fun _ => false)=true := by
  apply (Formula.eval_manual _ _).mpr
  have premise (a : Rule) (ha : a ∈ extended) : ∃ j, j ∈ a.1 := by
    unfold extended rules extra at ha
    repeat' (cases ha <;> first | exact ⟨_,.head _⟩ | rename_i ha)
  intro a ha h
  obtain ⟨j,hj⟩ := premise a ha
  exact False.elim (Bool.noConfusion (show false=true from h j hj))

theorem extended_only_sixteen :
    (Formula.manual extended).eval (fun j => decide (j=16))=false := by
  cases eq : (Formula.manual extended).eval (fun j => decide (j=16)) with
  | false => rfl
  | true =>
    have all := (Formula.eval_manual _ _).mp eq
    have h16 : Holds (Truth (fun j => decide (j=16))) [16] := by
      intro j hj
      cases hj with
      | head => rfl
      | tail _ t => cases t
    exact False.elim (Bool.noConfusion (show false=true from all ([16],0) (.head _) h16))

namespace Three
variable (h : Three Q e f i)
include h

theorem nontrivial (n : Nat) : ¬ Forced Q e f (.atom n) ∧
    Forced Q e f ((Formula.atom n).imply (.atom n)) ∧ ¬ (∀ a, Forced Q e f a) := by
  have failure : ¬ Forced Q e f (.atom n) := fun yes =>
    Bool.noConfusion (show false=true from
      (proof_iff _).mp ((h.forced_iff _).mp yes) (fun _ => false))
  exact ⟨failure,(h.forced_iff _).mpr ((proof_iff _).mpr
    (fun v => (Formula.eval_imply v _ _).mpr id)),fun all => failure (all _)⟩

theorem manual_control :
    (∀ n, Truth (fun j => decide (j<20)) n ↔ readings Q e f i n) ∧
    (Formula.manual extended).eval (fun j => decide (j<20))=true ∧
    (Formula.manual extended).eval (fun _ => false)=true ∧
    ¬ (∀ n, Truth (fun _ => false) n ↔ readings Q e f i n) ∧
    (Formula.manual extended).eval (fun j => decide (j=16))=false ∧
    ¬ Forced Q e f (Formula.manual extended) := by
  have real (n) : Truth (fun j => decide (j<20)) n ↔ readings Q e f i n :=
    ⟨fun g => (h.twenty n).mpr (of_decide_eq_true g),
      fun g => decide_eq_true ((h.twenty n).mp g)⟩
  refine ⟨real,(Formula.eval_manual _ _).mpr ?_,extended_dark,?_,extended_only_sixteen,?_⟩
  · intro a ha g
    exact (real _).mpr ((h.membership _).mpr ⟨a,ha,rfl,fun j hj => (real _).mp (g j hj)⟩)
  · intro eq
    exact Bool.noConfusion (show false=true from (eq 0).mpr ((h.twenty 0).mpr (by decide)))
  · intro g
    exact Bool.noConfusion (extended_only_sixteen.symm.trans
      ((proof_iff _).mp ((h.forced_iff _).mp g) _))

theorem rule_control (hr : r ∈ T) (hn : r.2 ∉ r.1) :
    Forced Q e f (Formula.consequence T (TestRule r)) ∧
    ¬ Forced Q e f (Formula.instruction r) ∧
    ¬ Forced Q e f (Formula.consequence (WithoutHead r.2 T) (TestRule r)) ∧
    (¬ ∃ p, LocalCheck.check (WithoutHead r.2 T) (TestRule r) p=true) ∧
    ∃ o w, Origin Q o ∧ Pins Q e f w ∧
      (Formula.manual (WithoutHead r.2 T)).Draw Q e f w e ∧
      (Formula.wiresOn r.1).Draw Q e f w e ∧ (Formula.wiresOn [r.2]).Draw Q e f w o := by
  have reject := missing_rejects T hn
  refine ⟨(h.forced_check _ _).mpr ?_,?_,fun g => reject ((h.forced_check _ _).mp g),
    reject,(h.countermodel _ _).resolve_left reject⟩
  · obtain ⟨j,hj⟩ := LocalCheck.single hr
    exact ⟨[j],hj⟩
  · intro g
    have valid := (Formula.eval_instruction (Missing r.2) r).mp
      ((proof_iff _).mp ((h.forced_iff _).mp g) _)
    exact missing_iff.mp (valid (missing_model T hn).2.1) rfl

theorem rule_independent (hr : r ∈ extended) :
    (∀ a, a ∈ WithoutHead r.2 extended ↔ a ∈ extended ∧ a≠r) ∧
    Forced Q e f (Formula.consequence extended (TestRule r)) ∧
    ¬ Forced Q e f (Formula.instruction r) ∧
    ¬ Forced Q e f (Formula.consequence (WithoutHead r.2 extended) (TestRule r)) ∧
    (¬ ∃ p, LocalCheck.check (WithoutHead r.2 extended) (TestRule r) p=true) ∧
    ∃ o w, Origin Q o ∧ Pins Q e f w ∧
      (Formula.manual (WithoutHead r.2 extended)).Draw Q e f w e ∧
      (Formula.wiresOn r.1).Draw Q e f w e ∧ (Formula.wiresOn [r.2]).Draw Q e f w o :=
  ⟨fun _ => erase_exact hr,h.rule_control hr (extended_proper r hr)⟩

#print axioms without_head
#print axioms extended_single_head
#print axioms erase_exact
#print axioms missing_model
#print axioms missing_rejects
#print axioms extended_dark
#print axioms extended_only_sixteen
#print axioms nontrivial
#print axioms manual_control
#print axioms rule_control
#print axioms rule_independent
end Three
end Concise.NativeIncidenceDiagram.LocalBook
