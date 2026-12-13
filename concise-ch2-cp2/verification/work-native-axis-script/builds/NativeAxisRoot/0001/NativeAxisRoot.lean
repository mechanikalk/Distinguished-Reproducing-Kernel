import NativeAxisLocal
import NativeAxisDecrease

/-! One distinguished mark suffices to control all the values. The
input of any rule is nonempty and every input is either this mark or
strictly earlier than the output. Descent forces the distinguished
value, and induction then supplies every required input. -/
set_option genInjectivity false
set_option maxHeartbeats 3200000
namespace Concise.NativeIncidenceDiagram.LocalBook.Axis
open NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop} {e f i t a b x root : X} {V W : X → Prop}

def Inputs (Q : X → X → Prop) (e f root a b : X) :=
  (∃ x, Hit Q e f x a) ∧ ∀ x, Hit Q e f x a → x=root ∨ Earlier Q e f x b

structure Rooted (Q : X → X → Prop) (e f t root : X) : Prop where
  mark : Mark Q e f root
  manual : Manual Q e f t
  start : ∀ o, Origin Q o → ∃ a, Entry Q e f t a o
  inputs : ∀ a b, Entry Q e f t a b → Inputs Q e f root a b

theorem RuleAt.mark (g : RuleAt Q e f t a b) : Mark Q e f b := by
  rcases g with ⟨_,_,c⟩|⟨_,pre⟩
  · exact c.2.1
  · exact pre.data.1

variable (h : Frame Q e f i)
include h

theorem Prefix.exists (m : Mark Q e f b) : ∃ a, Prefix Q e f b a := by
  refine m (fun b => ∃ a, Prefix Q e f b a)
    (fun o ho => ⟨o,fun _ start _ => start _ ho⟩) ?_
  rintro u v ⟨a,prev⟩ inc
  obtain ⟨_,cell⟩ := cell_exists h prev.data.1 (Word.mark prev.data.2 h)
  exact ⟨_,fun P start step => step _ _ _ _ (prev P start step) inc cell⟩

private theorem prefix_input (g : Prefix Q e f b a) (pos : ¬ Origin Q b) :
    ∃ x, Hit Q e f x a := by
  refine g (fun y u => ¬ Origin Q y → ∃ x, Hit Q e f x u)
    (fun _ ho p => False.elim (p ho)) ?_ pos
  exact fun j _ _ _ _ _ c _ => ⟨j,(hit_cell h c).mpr (.inl rfl)⟩

theorem Manual.output (m : Manual Q e f t) (mb : Mark Q e f b) :
    (∃ a, Entry Q e f t a b) ∨ ¬ ∃ a, Entry Q e f t a b := by
  refine m (fun w => (∃ a, Entry Q e f w a b) ∨ ¬ ∃ a, Entry Q e f w a b) ?_ ?_
  · exact fun _ ho => .inr (fun ⟨_,_,seen,_⟩ => hit_empty h ho seen)
  · rintro r tail w ⟨a,y,_,c⟩ ih cell
    rcases ih with ⟨_,_,hit,row⟩|absent
    · exact .inl ⟨_,_,(hit_cell h cell).mpr (.inr hit),row⟩
    have test : y=b ∨ y≠b := (mark_compare h c.2.1 mb).imp_right
      (fun g => g.elim (fun lt => lt.ne h) (fun gt => fun eq => gt.ne h eq.symm))
    rcases test with rfl|ne
    · exact .inl ⟨a,r,(hit_cell h cell).mpr (.inl rfl),c⟩
    apply Or.inr
    rintro ⟨u,z,seen,row⟩
    rcases (hit_cell h cell).mp seen with rfl|old
    · exact ne (cell_injective h c row).2
    · exact absent ⟨u,z,old,row⟩

theorem Manual.cover (m : Manual Q e f t) (mb : Mark Q e f b) :
    ∃ a, RuleAt Q e f t a b := by
  rcases m.output h mb with ⟨a,g⟩|absent
  · exact ⟨a,.inl g⟩
  · obtain ⟨a,pre⟩ := Prefix.exists h mb
    exact ⟨a,.inr ⟨absent,pre⟩⟩

namespace Rooted
variable (g : Rooted Q e f t root)
include g

theorem all_inputs (row : RuleAt Q e f t a b) : Inputs Q e f root a b := by
  rcases row with old|⟨absent,pre⟩
  · exact g.inputs _ _ old
  · exact ⟨prefix_input h pre (fun ho => absent (g.start _ ho)),
      fun _ seen => .inr (prefix_earlier h pre seen)⟩

theorem equivalent (s : Support Q e f t V) (m : Mark Q e f x) : V x ↔ V root := by
  refine m.strong h (fun z => V z ↔ V root) ?_
  intro b mb ih
  have prior (a : X) (row : RuleAt Q e f t a b) (y : X) (hit : Hit Q e f y a) :
      V y ↔ V root := by
    rcases (g.all_inputs h row).2 _ hit with rfl|lt
    · exact Iff.rfl
    · exact ih _ (hit_mark h hit) lt
  constructor
  · intro hv
    obtain ⟨a,row,ins⟩ := (s b).mp hv
    obtain ⟨y,hit⟩ := (g.all_inputs h row).1
    exact (prior a row y hit).mp (ins y hit)
  · intro seed
    obtain ⟨a,row⟩ := g.manual.cover h mb
    exact (s b).mpr ⟨a,row,fun y hit => (prior a row y hit).mpr seed⟩

theorem support_iff : Support Q e f t V ↔ ∀ x, V x ↔ Mark Q e f x ∧ V root := by
  constructor
  · intro s x
    refine ⟨fun hv => ?_,fun v => (g.equivalent h s v.1).mpr v.2⟩
    obtain ⟨_,row,_⟩ := (s x).mp hv
    exact ⟨row.mark,(g.equivalent h s row.mark).mp hv⟩
  · intro eq b
    constructor
    · intro hv
      obtain ⟨m,seed⟩ := (eq b).mp hv
      obtain ⟨a,row⟩ := g.manual.cover h m
      exact ⟨a,row,fun y hit => (eq y).mpr ⟨hit_mark h hit,seed⟩⟩
    · rintro ⟨_,row,ins⟩
      obtain ⟨y,hit⟩ := (g.all_inputs h row).1
      exact (eq b).mpr ⟨row.mark,((eq y).mp (ins y hit)).2⟩

theorem inhabited_iff : Support Q e f t V ∧ (∃ x, V x) ↔ ∀ x, V x ↔ Mark Q e f x := by
  constructor
  · rintro ⟨s,y,hy⟩ x
    have eq := (g.support_iff h).mp s
    exact ⟨fun v => ((eq x).mp v).1,fun m => (eq x).mpr ⟨m,((eq y).mp hy).2⟩⟩
  · intro eq
    have seed := (eq root).mpr g.mark
    exact ⟨(g.support_iff h).mpr (fun x => (eq x).trans
      ⟨fun m => ⟨m,seed⟩,And.left⟩),root,seed⟩

theorem unique (s : Support Q e f t V) (v : ∃ x, V x)
    (u : Support Q e f t W) (w : ∃ x, W x) : ∀ x, V x ↔ W x :=
  fun x => ((g.inhabited_iff h).mp ⟨s,v⟩ x).trans ((g.inhabited_iff h).mp ⟨u,w⟩ x).symm

end Rooted

#print axioms Inputs
#print axioms Rooted
#print axioms RuleAt.mark
#print axioms Prefix.exists
#print axioms Manual.output
#print axioms Manual.cover
#print axioms Rooted.all_inputs
#print axioms Rooted.equivalent
#print axioms Rooted.support_iff
#print axioms Rooted.inhabited_iff
#print axioms Rooted.unique
end Concise.NativeIncidenceDiagram.LocalBook.Axis
