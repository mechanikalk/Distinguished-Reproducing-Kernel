import NativeAxisSupport
import NativeAxisCompare

/-! The prefix places the preceding marks in reverse order. For the
initial book the outputs form an initial segment, so the prefix clause
starts exactly where the book stops. -/
set_option genInjectivity false
set_option maxHeartbeats 2600000
namespace Concise.NativeIncidenceDiagram.LocalBook.Axis
open NativeIncidencePlane (Origin Numeral)
open NativeClosureProof (Table)
variable {X : Type} {Q : X → X → Prop} {e f i t a b : X} {n : Nat} {T : Table}
variable (h : Frame Q e f i)
include h

private theorem make_prefix (key : Numeral Q e f n b) :
    ∃ a, Pack Q e f (Before n) a ∧ Prefix Q e f b a := by
  refine Nat.rec (motive := fun j => ∀ x, Numeral Q e f j x →
    ∃ u, Pack Q e f (Before j) u ∧ Prefix Q e f x u) ?_ ?_ n b key
  · exact fun o ho => ⟨o,.empty ho,fun _ start _ => start o ho⟩
  · rintro j ih y ⟨x,g,inc⟩
    obtain ⟨u,p,pre⟩ := ih x g
    obtain ⟨v,c⟩ := cell_exists h (Mark.of_numeral g) (p.mark h)
    exact ⟨v,.push g p c,fun S start step => step _ _ _ _ (pre S start step) inc c⟩

theorem prefix_iff : Prefix Q e f b a ↔ ∃ n, Numeral Q e f n b ∧ Pack Q e f (Before n) a := by
  constructor
  · intro g
    refine g (fun x u => ∃ n, Numeral Q e f n x ∧ Pack Q e f (Before n) u)
      (fun _ ho => ⟨0,ho,.empty ho⟩) ?_
    rintro x y u v ⟨j,key,p⟩ inc c
    exact ⟨j.succ,⟨x,key,inc⟩,.push key p c⟩
  · rintro ⟨j,key,p⟩
    obtain ⟨_,q,pre⟩ := make_prefix h key
    exact pack_single h q p ▸ pre

theorem entry_iff (base : Book Q e f T t) :
    Entry Q e f t a b ↔ ∃ r, r ∈ T ∧ Pack Q e f r.1 a ∧ Numeral Q e f r.2 b := by
  constructor
  · rintro ⟨z,hit,c⟩
    obtain ⟨r,hr,_,_,p,key,d⟩ := (base.member h (row_single h)).mp hit
    obtain ⟨rfl,rfl⟩ := cell_injective h c d
    exact ⟨r,hr,p,key⟩
  · rintro ⟨r,hr,p,key⟩
    obtain ⟨z,c⟩ := cell_exists h (p.mark h) (Mark.of_numeral key)
    exact ⟨z,(listed_test h base (r:=r) ⟨a,b,p,key,c⟩).mpr hr,c⟩

theorem entry_output (base : Book Q e f extended t) (key : Numeral Q e f n b) :
    (∃ u, Entry Q e f t u b) ↔ n<20 := by
  constructor
  · rintro ⟨_,g⟩
    obtain ⟨r,hr,_,k⟩ := (entry_iff h base).mp g
    exact (numeral_iff h k key).mp rfl ▸ extended_indexed.bound r hr
  · intro lt
    obtain ⟨r,hr,rfl⟩ := extended_indexed.cover n lt
    obtain ⟨u,p⟩ := pack h r.1
    exact ⟨u,(entry_iff h base).mpr ⟨r,hr,p,key⟩⟩

theorem rule_at_iff (base : Book Q e f extended t) :
    RuleAt Q e f t a b ↔ ∃ r, Listed r ∧ Pack Q e f r.1 a ∧ Numeral Q e f r.2 b := by
  constructor
  · rintro (old|⟨absent,pre⟩)
    · obtain ⟨r,hr,p,key⟩ := (entry_iff h base).mp old
      exact ⟨r,.inl hr,p,key⟩
    · obtain ⟨j,key,p⟩ := (prefix_iff h).mp pre
      have ge : 20 ≤ j := Nat.le_of_not_lt (fun lt => absent ((entry_output h base key).mpr lt))
      exact ⟨(Before j,j),.inr ⟨j,ge,rfl⟩,p,key⟩
  · rintro ⟨r,hr,p,key⟩
    rcases hr with old|⟨j,ge,rfl⟩
    · exact .inl ((entry_iff h base).mpr ⟨r,old,p,key⟩)
    · exact .inr ⟨fun g => Nat.not_lt_of_ge ge ((entry_output h base key).mp g),
        (prefix_iff h).mpr ⟨j,key,p⟩⟩

#print axioms make_prefix
#print axioms prefix_iff
#print axioms entry_iff
#print axioms entry_output
#print axioms rule_at_iff
end Concise.NativeIncidenceDiagram.LocalBook.Axis
