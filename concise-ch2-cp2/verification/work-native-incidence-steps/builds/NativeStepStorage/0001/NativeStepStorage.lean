import NativeStepLedger

/-! The transfer table and its eighteen question/proof pairs occupy
37 new registers. Only their initial readings are specified, together
with the same conditions on the original cells and two older archives.
Every projected state must then match the earlier canonical history. -/
set_option genInjectivity false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.TransferBook
open NativeIncidenceClaims (fullBits)
open Replay (project)
variable {X I : Type} {Q R : X → X → Prop} {k j : X → X → X}
  {cells : I → X → X} {s t a g : Bool}

abbrev Bank (I : Type) := Journal.JointBank I ⊕ Replay.Slots Task
def codes := Replay.record rules query answer
def original (u : PointState X (Bank I)) : PointState X I := Journal.original (project u)

def Stores (k j : X → X → X) (cells : I → X → X) (Q : X → X → Prop)
    (s t : Bool) (q : Nat → PointState X (Bank I)) :=
  PointRun k j (q 0).cell Q s t q ∧
    (∀ z x, (original (q 0)).cell z x=cells z x) ∧
    Journal.WrittenBooks Q (project (q 0)) ∧
    ∀ z, Reads Q (q 0) (.inr z) (codes z)

variable {q r : Nat → PointState X (Bank I)} {p : Nat → PointState X (Journal.JointBank I)}

theorem Stores.stored (h : Stores k j cells Q s t q) :
    Replay.Stored k j (project (q 0)).cell Q fullBits s t codes q :=
  ⟨h.1.runs,fun _ _ => rfl,h.2.2.2⟩

theorem Stores.journal (h : Stores k j cells Q s t q) :
    Journal.Stores k j cells Q s t (fun n => project (q n)) :=
  ⟨h.stored.original.points,h.2.1,h.2.2.1⟩

theorem Stores.checked (h : Stores k j cells Q s t q) (n : Nat) :
    Replay.Checked rules query Q (q n) := h.stored.checked accepted n

theorem Stores.cycle (h : Stores k j cells Q s t q) (n : Nat) :
    PointCycle Q q n := h.1.cycle n

theorem Stores.later (h : Stores k j cells Q s t q) (n : Nat) (b c : Bool) :
    ∃ u v, Stores u v (original (q n)).cell Q b c (fun m => q (n+m)) ∧
      PointPair u v ∧ Incidence u=Q ∧ Incidence v=Q := by
  obtain ⟨u,v,hp,hu,hk,hj⟩ := h.1.later n b c
  exact ⟨u,v,⟨hp,fun _ _ => rfl,h.journal.written n,h.stored.reads n⟩,hu,hk,hj⟩

theorem Stores.unique (h : Stores k j cells Q s t q) (v : Stores k j cells R a g r) :
    Q=R ∧ s=a ∧ t=g ∧ q=r := by
  obtain ⟨he,hs,ht,hp⟩ := h.journal.unique v.journal
  have hc : (project (q 0)).cell=(project (r 0)).cell :=
    congrArg PointState.cell (congrFun hp 0)
  have hw := h.stored
  rw [hc] at hw
  exact ⟨he,hs,ht,(hw.unique v.stored).2.2.2.2⟩

theorem extend (h : Journal.Stores k j cells Q s t p) :
    ∃ q, Stores k j cells Q s t q ∧ ∀ n, project (q n)=p n := by
  obtain ⟨q,hq,hp,_⟩ := Replay.store h.1.runs codes
  refine ⟨q,⟨hq.1.points,?_,?_,hq.2.2⟩,fun n => (hp n).1⟩
  · unfold original
    rw [(hp 0).1]
    exact h.2.1
  · rw [(hp 0).1]
    exact h.2.2

theorem storage_iff (k j : X → X → X) (cells : I → X → X) :
    PointPair k j ↔ ∃ s t q, Stores k j cells (Incidence k) s t q ∧
      (∀ R a g r, Stores k j cells R a g r → R=Incidence k ∧ a=s ∧ g=t ∧ r=q) := by
  constructor
  · intro h
    obtain ⟨s,t,p,hp,_⟩ := (Journal.journal_solution k j cells).mp h
    obtain ⟨q,hq,_⟩ := extend hp
    exact ⟨s,t,q,hq,fun _ _ _ _ hr => hr.unique hq⟩
  · rintro ⟨_,_,_,h,_⟩
    exact h.1.observed.1

#print axioms Stores
#print axioms Stores.stored
#print axioms Stores.journal
#print axioms Stores.checked
#print axioms Stores.cycle
#print axioms Stores.later
#print axioms Stores.unique
#print axioms extend
#print axioms storage_iff
end Concise.NativeIncidenceDiagram.TransferBook
