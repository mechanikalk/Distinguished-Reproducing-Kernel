import NativeReplayStorage

/-! The table, each question and each proposed proof occupy distinct cells.
Check the numbers read from the moving frame. Acceptance is independent of
the procedure that produced those numbers. -/
set_option genInjectivity false
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
namespace Concise.NativeIncidenceDiagram.Replay
open NativeClosureProof
open NativeIncidenceArchive (tableWire)
open NativeUniquePairCodecs.Tokens (encode decode decode_encode)

abbrev Slots (J : Type) := Option (J × Bool)

variable {X I J : Type} {Q : X → X → Prop} {b : Nat → Bool} {s t : Bool}
  {k j : X → X → X} {cells : I → X → X}
  {u v : PointState X (I ⊕ Slots J)} {q : Nat → PointState X (I ⊕ Slots J)}
  {T : Table} {problems : J → Question} {proofs : J → Proof}

def record (T : Table) (problems : J → Question) (proofs : J → Proof) : Slots J → Nat
  | none => encode tableWire T
  | some (i,false) => encodeQuestion (problems i)
  | some (i,true) => encodeProof (proofs i)

def Checked (T : Table) (problems : J → Question) (Q : X → X → Prop)
    (u : PointState X (I ⊕ Slots J)) : Prop :=
  ∃ r, Reads Q u (.inr none) r ∧ decode tableWire r=some T ∧
    ∀ i, ∃ a p, Reads Q u (.inr (some (i,false))) a ∧
      Reads Q u (.inr (some (i,true))) p ∧
      decode questionWire a=some (problems i) ∧ raw T a p=true

theorem Checked.replay (h : Checked T problems Q u) (j : J) (n : Nat) :
    n ∈ (problems j).2 ↔ ∀ V, Models V T → Holds V (problems j).1 → V n := by
  obtain ⟨_,_,_,hs⟩ := h
  obtain ⟨a,p,_,_,ha,hp⟩ := hs j
  obtain ⟨d,w,hd,_,hc⟩ := (raw_iff _ _ _).mp hp
  have he := Option.some.inj (ha.symm.trans hd)
  rw [he]
  exact least hc n

/-- Preservation applies to every accepted encoding, even in a history
that was initialized without using record. -/
theorem checked_step {r : Relabel Q Q} (hr : Rotation Q u.e u.f r) (h : Step Q s u k v) :
    Checked T problems Q u ↔ Checked T problems Q v := by
  have hs := read_step hr h
  constructor
  · rintro ⟨a,ha,hd,hp⟩
    refine ⟨a,(hs _ _).mp ha,hd,fun i => ?_⟩
    obtain ⟨x,y,hx,hy,eq,hv⟩ := hp i
    exact ⟨x,y,(hs _ _).mp hx,(hs _ _).mp hy,eq,hv⟩
  · rintro ⟨a,ha,hd,hp⟩
    refine ⟨a,(hs _ _).mpr ha,hd,fun i => ?_⟩
    obtain ⟨x,y,hx,hy,eq,hv⟩ := hp i
    exact ⟨x,y,(hs _ _).mpr hx,(hs _ _).mpr hy,eq,hv⟩

theorem checked_at {initial : I ⊕ Slots J → X → X} (h : Runs k j initial Q b s t q)
    (n : Nat) : Checked T problems Q (q 0) ↔ Checked T problems Q (q n) := by
  induction n with
  | zero => exact Iff.rfl
  | succ n ih =>
    obtain ⟨l⟩ := (compatible_iff _).mp h.compatible
    obtain ⟨_,_,hs⟩ := h.2.2.2.2.2 n
    obtain ⟨_,hr⟩ := rotation_of_frame l hs.1
    exact ih.trans (checked_step hr hs)

theorem Stored.checked_iff {code : Slots J → Nat}
    (h : Stored k j cells Q b s t code q) (T : Table) (problems : J → Question) (n : Nat) :
    Checked T problems Q (q n) ↔
      decode tableWire (code none)=some T ∧
      ∀ i, decode questionWire (code (some (i,false)))=some (problems i) ∧
        raw T (code (some (i,false))) (code (some (i,true)))=true := by
  constructor
  · rintro ⟨r,hr,hd,hp⟩
    rw [(h.read_iff n _ _).mp hr] at hd
    refine ⟨hd,fun i => ?_⟩
    obtain ⟨a,p,ha,hp,eq,hv⟩ := hp i
    rw [(h.read_iff n _ _).mp ha] at eq hv
    rw [(h.read_iff n _ _).mp hp] at hv
    exact ⟨eq,hv⟩
  · rintro ⟨hd,hp⟩
    exact ⟨_,h.reads n none,hd,fun i => ⟨_,_,h.reads n (some (i,false)),
      h.reads n (some (i,true)),hp i⟩⟩

theorem Stored.record_iff (h : Stored k j cells Q b s t (record T problems proofs) q)
    (U : Table) (queries : J → Question) (n : Nat) :
    Checked U queries Q (q n) ↔ T=U ∧
      ∀ i, problems i=queries i ∧ complete U (problems i) (proofs i)=true := by
  rw [h.checked_iff]
  simp only [record,raw_encode]
  simp only [encodeQuestion,decode_encode,Option.some.injEq]

theorem Stored.checked (h : Stored k j cells Q b s t (record T problems proofs) q)
    (hc : ∀ j, complete T (problems j) (proofs j)=true) (n : Nat) :
    Checked T problems Q (q n) :=
  (h.record_iff _ _ n).mpr ⟨rfl,fun i => ⟨rfl,hc i⟩⟩

theorem Stored.wrong_table (h : Stored k j cells Q b s t (record T problems proofs) q)
    {U : Table} (hu : T≠U) (n : Nat) : ¬ Checked U problems Q (q n) :=
  fun hq => hu ((h.record_iff _ _ n).mp hq).1

theorem Stored.wrong_question (h : Stored k j cells Q b s t (record T problems proofs) q)
    {queries : J → Question} (i : J) (hi : problems i≠queries i) (n : Nat) :
    ¬ Checked T queries Q (q n) :=
  fun hq => hi (((h.record_iff _ _ n).mp hq).2 i).1

theorem Stored.bad_proof (h : Stored k j cells Q b s t (record T problems proofs) q)
    (i : J) (hi : proofs i=[T.length]) (n : Nat) : ¬ Checked T problems Q (q n) := by
  intro hq
  have hc := (((h.record_iff _ _ n).mp hq).2 i).2
  simp [hi,complete,check,run] at hc

#print axioms Checked
#print axioms Checked.replay
#print axioms checked_step
#print axioms checked_at
#print axioms Stored.checked_iff
#print axioms Stored.record_iff
#print axioms Stored.checked
#print axioms Stored.wrong_table
#print axioms Stored.wrong_question
#print axioms Stored.bad_proof
end Concise.NativeIncidenceDiagram.Replay
