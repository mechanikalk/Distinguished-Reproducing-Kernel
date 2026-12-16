import NativeAxisSupport
import NativeAxisReach

/-! A point instruction has a one-key execution. When the initial
table lacks an output, prepend the instruction with the earlier
addresses as its premises. Its output is absent from those premises,
and exact support validates the resulting table. -/
set_option genInjectivity false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Axis
open NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop} {e f i o x t a b : X} {V : X → Prop}

theorem Support.models (u : Support Q e f t V) : Models Q e f V t :=
  fun r a b hit cell inputs => (u b).mpr ⟨a,.inl ⟨r,hit,cell⟩,inputs⟩

theorem Prefix.data (g : Prefix Q e f b a) : Mark Q e f b ∧ Tape Q e f a :=
  g (fun b a => Mark Q e f b ∧ Tape Q e f a)
    (fun _ ho => ⟨Mark.zero ho,Word.empty ho⟩)
    (fun _ _ _ _ prev inc cell => ⟨prev.1.step inc,Word.push prev.2 prev.1 cell⟩)

variable (h : Frame Q e f i)
include h

theorem prefix_earlier (g : Prefix Q e f b a) (hit : Hit Q e f x a) : Earlier Q e f x b := by
  obtain ⟨_,ho⟩ := h.reflection.origin
  have p := h.moves
  refine g (fun j u => Hit Q e f x u → Earlier Q e f x j)
    (fun _ hz seen => False.elim (hit_empty h hz seen)) ?_ hit
  intro _ _ _ _ prev inc cell seen
  rcases (hit_cell h cell).mp seen with rfl|old
  · exact ⟨_,_,Mark.zero ho,p.commute ho (p.plus_zero (.inl rfl) ho),inc⟩
  · exact (prev old).right h (Mark.unit h) inc

theorem prefix_missing (g : Prefix Q e f b a) : ¬ Hit Q e f b a :=
  fun hit => (prefix_earlier h g hit).ne h rfl

theorem local_repair (m : Manual Q e f t) (g : Entry Q e f t a b) (ho : Origin Q o) :
    ∃ y k s, Cell Q e f b o y ∧ Cell Q e f k o s ∧ Accept Q e f t a y s := by
  obtain ⟨_,hit,row⟩ := g
  obtain ⟨k,mk,loc⟩ := hit_locate h hit
  have tape := m.premises h hit row
  have ready := (ready_iff h tape).mpr (fun _ g => g)
  obtain ⟨y,target⟩ := cell_exists h row.2.1 (Mark.zero ho)
  obtain ⟨s,key⟩ := cell_exists h mk (Mark.zero ho)
  obtain ⟨z,out⟩ := cell_exists h row.2.1 row.1
  have run := Run.step key loc row ready out (Run.stop ho)
  have final : Ready Q e f z y :=
    fun _ empty push => push _ _ _ target ((hit_cell h out).mpr (.inl rfl)) (empty o ho)
  exact ⟨y,k,s,target,key,z,run,final⟩

theorem supported_table (m : Manual Q e f t) (u : Support Q e f t V)
    (g : RuleAt Q e f t a b) :
    ∃ d, (d=t ∨ ∃ r, Cell Q e f a b r ∧ Cell Q e f r t d) ∧
      Manual Q e f d ∧ Models Q e f V d ∧ Entry Q e f d a b := by
  rcases g with entry|⟨absent,prefix⟩
  · exact ⟨t,.inl rfl,m,u.models,entry⟩
  obtain ⟨mb,ta⟩ := prefix.data
  obtain ⟨r,row⟩ := cell_exists h (Word.mark ta h) mb
  obtain ⟨d,top⟩ := cell_exists h (row.mark h) (Word.mark m h)
  refine ⟨d,.inr ⟨r,row,top⟩,Word.push m ⟨a,b,ta,row⟩ top,?_,
    r,(hit_cell h top).mpr (.inl rfl),row⟩
  intro z x y hit c inputs
  rcases (hit_cell h top).mp hit with rfl|old
  · obtain ⟨rfl,rfl⟩ := cell_injective h row c
    exact (u _).mpr ⟨_,.inr ⟨absent,prefix⟩,inputs⟩
  · exact u.models z x y old c inputs

theorem support_repair (m : Manual Q e f t)
    (proper : ∀ a b, Entry Q e f t a b → ¬ Hit Q e f b a)
    (u : Support Q e f t V) (ho : Origin Q o) (v : V b) :
    ∃ a d y k s, RuleAt Q e f t a b ∧ Holds Q e f V a ∧ ¬ Hit Q e f b a ∧
      (d=t ∨ ∃ r, Cell Q e f a b r ∧ Cell Q e f r t d) ∧
      Manual Q e f d ∧ Models Q e f V d ∧ Entry Q e f d a b ∧
      Cell Q e f b o y ∧ Cell Q e f k o s ∧ Accept Q e f d a y s := by
  obtain ⟨a,g,inputs⟩ := (u b).mp v
  have miss := g.elim (proper a b) (fun e => prefix_missing h e.2)
  obtain ⟨d,ext,manual,model,entry⟩ := supported_table h m u g
  obtain ⟨y,k,s,target,key,ok⟩ := local_repair h manual entry ho
  exact ⟨a,d,y,k,s,g,inputs,miss,ext,manual,model,entry,target,key,ok⟩

/-- Only the semantic facts about the chosen table and the accepted
execution are needed to read back the conclusion. -/
theorem accepted_output {d y s : X} (model : Models Q e f V d) (inputs : Holds Q e f V a)
    (target : Cell Q e f b o y) (ok : Accept Q e f d a y s) : V b :=
  sound h ok V model inputs b ((hit_cell h target).mpr (.inl rfl))

#print axioms Support.models
#print axioms Prefix.data
#print axioms prefix_earlier
#print axioms prefix_missing
#print axioms local_repair
#print axioms supported_table
#print axioms support_repair
#print axioms accepted_output
end Concise.NativeIncidenceDiagram.LocalBook.Axis
