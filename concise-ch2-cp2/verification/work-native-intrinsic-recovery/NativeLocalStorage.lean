import NativeLocalQueries

/-! The local table, eighteen questions and their traces occupy 37
additional registers. Projection recovers the transfer history at
every time, while numeral readings identify the actual proofs. -/
set_option genInjectivity false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook
open NativeIncidenceClaims (fullBits)
open NativeIncidenceArchive (tableWire)
open NativeUniquePairCodecs.Tokens (decode decode_encode)
open NativeClosureProof (questionWire proofWire)
open Replay (project)
variable {X I : Type} {Q R : X → X → Prop} {k j : X → X → X}
  {cells : I → X → X} {s t a g : Bool}

abbrev Bank (I : Type) := TransferBook.Bank I ⊕ Replay.Slots Task
def codes := Replay.record rules query answer
def original (u : PointState X (Bank I)) : PointState X I := TransferBook.original (project u)

def Stores (k j : X → X → X) (cells : I → X → X) (Q : X → X → Prop)
    (s t : Bool) (q : Nat → PointState X (Bank I)) :=
  TransferBook.Stores k j cells Q s t (fun n => project (q n)) ∧
  Replay.Stored k j (project (q 0)).cell Q fullBits s t codes q

def LocalChecked (Q : X → X → Prop) (u : PointState X (Bank I)) :=
  ∃ r, Reads Q u (.inr none) r ∧ decode tableWire r=some rules ∧
    ∀ i, ∃ a p, Reads Q u (.inr (some (i,false))) a ∧
      Reads Q u (.inr (some (i,true))) p ∧
      decode questionWire a=some (query i) ∧ decode proofWire p=some (answer i) ∧
      LocalCheck.check rules (query i) (answer i)=true

variable {q r : Nat → PointState X (Bank I)} {p : Nat → PointState X (TransferBook.Bank I)}

theorem Stores.checked (h : Stores k j cells Q s t q) (n : Nat) :
    Replay.Checked rules query Q (q n) := h.2.checked accepted n

theorem Stores.local_checked (h : Stores k j cells Q s t q) (n : Nat) :
    LocalChecked Q (q n) := by
  refine ⟨_,h.2.reads n none,decode_encode _ _,fun i => ⟨_,_,h.2.reads n (some (i,false)),
    h.2.reads n (some (i,true)),decode_encode _ _,decode_encode _ _,?_⟩⟩
  rw [LocalCheck.check_eq]
  exact ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp (accepted i)).1).1

theorem Stores.cycle (h : Stores k j cells Q s t q) (n : Nat) :
    PointCycle Q q n := h.2.1.points.cycle n

theorem Stores.later (h : Stores k j cells Q s t q) (n : Nat) (b c : Bool) :
    ∃ u v, Stores u v (original (q n)).cell Q b c (fun m => q (n+m)) ∧
      PointPair u v ∧ Incidence u=Q ∧ Incidence v=Q := by
  obtain ⟨u,v,hp,hu,hk,hj⟩ := h.2.1.points.later n b c
  have hs : Replay.Stored u v (project (q n)).cell Q fullBits b c codes (fun m => q (n+m)) :=
    ⟨hp.runs,fun _ _ => rfl,h.2.reads n⟩
  exact ⟨u,v,⟨⟨hs.original.points,fun _ _ => rfl,h.1.journal.written n,h.1.stored.reads n⟩,
    hs⟩,hu,hk,hj⟩

theorem Stores.unique (h : Stores k j cells Q s t q) (v : Stores k j cells R a g r) :
    Q=R ∧ s=a ∧ t=g ∧ q=r := by
  obtain ⟨he,hs,ht,hp⟩ := h.1.unique v.1
  have hc : (project (q 0)).cell=(project (r 0)).cell :=
    congrArg PointState.cell (congrFun hp 0)
  have hw := h.2
  rw [hc] at hw
  exact ⟨he,hs,ht,(hw.unique v.2).2.2.2.2⟩

theorem extend (h : TransferBook.Stores k j cells Q s t p) :
    ∃ q, Stores k j cells Q s t q ∧ ∀ n, project (q n)=p n := by
  obtain ⟨q,hq,hp,_⟩ := Replay.store h.1.runs codes
  have eq : (fun n => project (q n))=p := funext fun n => (hp n).1
  refine ⟨q,⟨?_,?_⟩,fun n => (hp n).1⟩
  · rw [eq]
    exact h
  · rw [(hp 0).1]
    exact hq

theorem storage_iff (k j : X → X → X) (cells : I → X → X) :
    PointPair k j ↔ ∃ s t q, Stores k j cells (Incidence k) s t q ∧
      (∀ R a g r, Stores k j cells R a g r → R=Incidence k ∧ a=s ∧ g=t ∧ r=q) := by
  constructor
  · intro h
    obtain ⟨s,t,p,hp,_⟩ := (TransferBook.storage_iff k j cells).mp h
    obtain ⟨q,hq,_⟩ := extend hp
    exact ⟨s,t,q,hq,fun _ _ _ _ hr => hr.unique hq⟩
  · rintro ⟨_,_,_,h,_⟩
    exact h.1.1.observed.1

#print axioms Stores
#print axioms LocalChecked
#print axioms Stores.checked
#print axioms Stores.local_checked
#print axioms Stores.cycle
#print axioms Stores.later
#print axioms Stores.unique
#print axioms extend
#print axioms storage_iff
end Concise.NativeIncidenceDiagram.LocalBook
