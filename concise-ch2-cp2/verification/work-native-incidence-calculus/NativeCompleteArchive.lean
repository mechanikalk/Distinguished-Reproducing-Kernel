import NativeClaimRecovery

/-! Each claim has its own checked recovery after removing its index.
All questions and derivations use the same table in the signed state. -/
noncomputable section
set_option genInjectivity false
set_option maxRecDepth 10000
set_option maxHeartbeats 2200000
namespace Concise.NativeCompleteArchive
open NativeClosureProof NativeIncidenceClaims NativeClaimRecovery NativeIncidenceArchive
open NativeJointSigned (Input orbit content)
open NativeSignedMembership (withCells orbit_cells sourceView naturalSection natural_injective)
open NativeCompletedScalarAlgebra (Scalar)
variable {I : Type} {sign : Bool}

abbrev Claim := Fin 30
abbrev Cell := Claim × Bool
abbrev Registers (I : Type) := Index (I ⊕ Cell)

def rows (c : Cell) : Nat :=
  if c.2 then encodeProof (derivation c.1) else encodeQuestion (trial c.1)

def extended (s : Input sign I) : Input sign (I ⊕ Cell) :=
  withCells s (fun c => (rows c : Scalar))

def prepare (s : Input sign I) : Input sign (Registers I) := load (extended s) answer

def cell (c : Cell) : Registers I := .inl (.inl (.inl (.inr c)))
def tableCell : Registers I := .inl (.inl (.inr none))

def Filed (a : Input sign (Registers I)) (i : Claim) : Prop :=
  ∃ r p, content a tableCell=naturalSection sign r ∧
    content a (cell (i,false))=naturalSection sign (encodeQuestion (trial i)) ∧
    content a (cell (i,true))=naturalSection sign p ∧
    verify r (encodeQuestion (trial i)) p=true

def Archive (a : Input sign (Registers I)) := Supports a ∧ ∀ i, Filed a i

theorem filed_iff (a : Input sign (Registers I)) (i : Claim) (r p : Nat)
    (ht : content a tableCell=naturalSection sign r)
    (hq : content a (cell (i,false))=naturalSection sign (encodeQuestion (trial i)))
    (hp : content a (cell (i,true))=naturalSection sign p) :
    Filed a i ↔ verify r (encodeQuestion (trial i)) p=true := by
  constructor
  · rintro ⟨r',p',hr,_,hp',hv⟩
    rw [natural_injective (ht.symm.trans hr),natural_injective (hp.symm.trans hp')]
    exact hv
  · exact fun h => ⟨r,p,ht,hq,hp,h⟩

theorem motion (s : Input sign I) (t : Nat) : orbit (prepare s) t=prepare (orbit s t) := by
  rw [prepare,at_time,extended,orbit_cells]
  rfl

theorem filed (s : Input sign I) (i : Claim) : Filed (prepare s) i := by
  apply (filed_iff _ _ tableCode (encodeProof (derivation i)) rfl rfl rfl).mpr
  rw [verify_iff,tableCode,NativeUniquePairCodecs.Tokens.decode_encode,raw_encode]
  exact ⟨rfl,restores i⟩

theorem intact (s : Input sign I) (t : Nat) :
    let a := orbit (prepare s) t
    Archive a ∧ sourceView (sourceView (sourceView (sourceView a)))=orbit s t ∧
      ∀ i, content a (.inl (.inl (.inl (.inl i))))=content (orbit s t) i := by
  intro a
  have he : a=prepare (orbit s t) := motion s t
  exact ⟨⟨present (extended s) t,fun i => he ▸ filed (orbit s t) i⟩,
    congrArg (fun b => sourceView (sourceView (sourceView (sourceView b)))) he,
    fun i => congrArg (fun b => content b (.inl (.inl (.inl (.inl i))))) he⟩

/-- The read-back works for an arbitrary accepted archive, with no
assumption of a particular proof number or method of preparation. -/
theorem recovered {a : Input sign (Registers I)} {i : Claim} (h : Filed a i) :
    i.val ∉ without i ∧ ∀ V, Models V theory → Holds V (without i) → V i.val := by
  obtain ⟨r,p,_,_,_,hv⟩ := h
  exact ⟨excluded i,(raw_least (q:=trial i) ((verify_iff _ _ _).mp hv).2 i.val).mp
    (List.mem_range.mpr i.isLt)⟩

theorem all_laws {a : Input sign (Registers I)} (h : Archive a) {m : Nat}
    (u v : NativeSelection.Vec m) (P : NativeRelationSelection.Relation m)
    (hs : NativeRelationSelection.Stable u v P) (i : Claim) :
    i.val ∉ without i ∧ Holds (holds u v P) (without i) ∧ holds u v P i.val := by
  have other : Holds (holds u v P) (without i) := by
    intro j hj
    exact (meaning (h.1 .stable) j).mp (List.mem_range.mpr ((without_iff i j).mp hj).1)
      _ (valid u v P) ((stable_iff _ _ _).mpr hs)
  obtain ⟨he,hr⟩ := recovered (h.2 i)
  exact ⟨he,other,hr _ (valid _ _ _) other⟩

end Concise.NativeCompleteArchive
