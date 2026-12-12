import NativeIncidenceClosure

/-! One numerical table, three questions, and three generated proofs
on additional singleton rows. Each answer is read from the current
state. Projecting the old and new cells out recovers the source. -/
set_option genInjectivity false
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
namespace Concise.NativeIncidenceArchive
open NativeClosureProof NativeIncidenceClaims
open NativeUniquePairCodecs.Tokens (Codec tag list pair index encode decode decode_encode)
open NativeJointSigned (Family Input content orbit)
open NativeSignedMembership (SixIndex naturalSection natural_injective withCells orbit_cells
  sourceView six_orbit)
open NativeProbeMembership (prepare)
open NativeProbeChecker (evidenceCode)
open NativeCompletedScalarAlgebra (Scalar)

def tableWire : Codec Table := tag 14 (by decide) (list (pair (list index) index))
def tableCode : Nat := encode tableWire theory

def verify (r q p : Nat) : Bool :=
  match decode tableWire r with
  | none => false
  | some T => decide (T=theory) && raw T q p

theorem verify_iff (r q p : Nat) :
    verify r q p=true ↔ decode tableWire r=some theory ∧ raw theory q p=true := by
  unfold verify
  cases decode tableWire r with
  | none => simp
  | some T =>
    by_cases ht : T=theory
    · subst T
      simp
    · simp [ht]

def ask (s : Start) := encodeQuestion (question s)
def answer (s : Start) := encodeProof (generated s)
theorem accepted (s : Start) : verify tableCode (ask s) (answer s)=true := by
  rw [verify_iff,tableCode,decode_encode,ask,answer,raw_encode]
  exact ⟨rfl,checked _⟩

theorem changed_table (T : Table) (h : T≠theory) (q p : Nat) :
    verify (encode tableWire T) q p=false := by
  unfold verify
  simp [decode_encode,h]

theorem bad_proof (s : Start) :
    verify tableCode (ask s) (encodeProof [theory.length])=false := by
  have hh : complete theory (question s) [theory.length]=false := by
    simp [complete,check,run,List.getElem?_eq_none (Nat.le_refl _)]
  unfold verify tableCode ask
  rw [decode_encode]
  simp [raw_encode,hh]

abbrev Slot := Option (Start × Bool)
abbrev Index (I : Type) := SixIndex (I ⊕ Slot)

def records (p : Start → Nat) : Slot → Nat
  | none => tableCode
  | some (s,false) => ask s
  | some (s,true) => p s

noncomputable section
variable {I : Type} {sign : Bool}
def load (s : Input sign I) (p : Start → Nat) : Input sign (Index I) :=
  prepare (withCells s (fun j => (records p j : Scalar))) evidenceCode

def read (a : Input sign (Index I)) (j : Slot) := content a (.inl (.inl (.inr j)))

def Uses (a : Input sign (Index I)) (s : Start) : Prop :=
  ∃ r q p, read a none=naturalSection sign r ∧ read a (some (s,false))=naturalSection sign q ∧
    read a (some (s,true))=naturalSection sign p ∧ q=ask s ∧ verify r q p=true

def Supports (a : Input sign (Index I)) := ∀ s, Uses a s

theorem at_time (s : Input sign I) (p : Start → Nat) (t : Nat) :
    orbit (load s p) t=load (orbit s t) p := by
  unfold load prepare
  rw [six_orbit,orbit_cells]

theorem unchanged (s : Input sign I) (p : Start → Nat) (t : Nat) :
    let a := orbit (load s p) t
    sourceView (sourceView (sourceView a))=orbit s t ∧
    ∀ i, content a (.inl (.inl (.inl i)))=content (orbit s t) i := by
  rw [at_time]
  exact ⟨rfl,fun _ => rfl⟩

theorem read_at (s : Input sign I) (p : Start → Nat) (t : Nat) (j : Slot) :
    read (orbit (load s p) t) j=naturalSection sign (records p j) := by
  rw [at_time]
  rfl

theorem uses_iff (s : Input sign I) (p : Start → Nat) (t : Nat) (i : Start) :
    Uses (orbit (load s p) t) i ↔ verify tableCode (ask i) (p i)=true := by
  constructor
  · rintro ⟨r,q,b,h₁,h₂,h₃,_,hv⟩
    have h := read_at s p t
    have hr : tableCode=r := natural_injective ((h none).symm.trans h₁)
    have hq : ask i=q := natural_injective ((h (some (i,false))).symm.trans h₂)
    have hb : p i=b := natural_injective ((h (some (i,true))).symm.trans h₃)
    rw [hr,hq,hb]
    exact hv
  · exact fun hv => ⟨_,_,_,read_at s p t none,read_at s p t (some (i,false)),
      read_at s p t (some (i,true)),rfl,hv⟩

theorem present (s : Input sign I) (t : Nat) : Supports (orbit (load s answer) t) :=
  fun i => (uses_iff _ _ _ i).mpr (accepted i)

theorem reject_at (s : Input sign I) (t : Nat) (i : Start) :
    ¬Uses (orbit (load s (fun _ => encodeProof [theory.length])) t) i := by
  intro h
  exact Bool.noConfusion ((bad_proof i).symm.trans ((uses_iff _ _ _ _).mp h))

theorem meaning {a : Input sign (Index I)} {s : Start} (h : Uses a s) (i : Nat) :
    i ∈ conclusions s ↔ ∀ V, Models V theory → Holds V (premises s) → V i := by
  obtain ⟨r,q,p,_,_,_,rfl,hv⟩ := h
  exact raw_least (q:=question s) ((verify_iff _ _ _).mp hv).2 i

end
end Concise.NativeIncidenceArchive
