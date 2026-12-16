import NativePointNumeral
import NativeRealizedRotation

/-! The 33 computations occupy one shared table and 33 pairs of point
registers. Solve for their values in a given frame, without supplying
the encoding of any answer as an input to preparation. -/
set_option genInjectivity false
set_option maxRecDepth 13000
set_option maxHeartbeats 2400000
namespace Concise.NativeIncidenceDiagram.Book
open NativeIncidencePlane (ChartMap)
open NativeIncidenceClaims (Start question checked theory holds valid reverse_iff)
open NativeClaimRecovery (trial derivation restores without without_iff excluded)
open NativeClosureProof (Question Proof Models Holds encodeQuestion encodeProof raw_encode raw_least)
open NativeIncidenceArchive (tableCode tableWire verify verify_iff)
open NativeRelationSelection (orthogonal)
open NativeSelection (Vec)
variable {X I : Type} {Q : X → X → Prop} {sign : Bool}

abbrev Task := Start ⊕ Fin 30
abbrev Slot := Option (Task × Bool)
abbrev Bank (I : Type) := I ⊕ Slot

def query : Task → Question
  | .inl s => question s
  | .inr i => trial i

def solve : Task → Proof
  | .inl s => NativeIncidenceClaims.generated s
  | .inr i => derivation i

def code : Slot → Nat
  | none => tableCode
  | some (j,false) => encodeQuestion (query j)
  | some (j,true) => encodeProof (solve j)

theorem correct (j : Task) :
    verify tableCode (encodeQuestion (query j)) (encodeProof (solve j))=true := by
  rw [verify_iff,tableCode,NativeUniquePairCodecs.Tokens.decode_encode,raw_encode]
  exact ⟨rfl,by cases j with
    | inl s => exact checked s
    | inr i => exact restores i⟩

def Extension (Q : X → X → Prop) (s : PointState X I) (u : PointState X (Bank I)) :=
  u.e=s.e ∧ u.f=s.f ∧ (∀ i x, u.cell (.inl i) x=s.cell i x) ∧
    ∀ j, Reads Q u (.inr j) (code j)

def Filed (Q : X → X → Prop) (u : PointState X (Bank I)) (j : Task) :=
  ∃ r p, Reads Q u (.inr none) r ∧
    Reads Q u (.inr (some (j,false))) (encodeQuestion (query j)) ∧
    Reads Q u (.inr (some (j,true))) p ∧ verify r (encodeQuestion (query j)) p=true

def Archive (Q : X → X → Prop) (u : PointState X (Bank I)) := ∀ j, Filed Q u j

theorem prepared {s : PointState X I} {u : PointState X (Bank I)} (h : Extension Q s u) :
    Archive Q u :=
  fun j => ⟨tableCode,encodeProof (solve j),h.2.2.2 none,h.2.2.2 (some (j,false)),
    h.2.2.2 (some (j,true)),correct j⟩

theorem prepare (l : Relabel (@orthogonal 2) Q) (s : PointState X I) (h : Frame Q s.e s.f) :
    ∃ u, Extension Q s u ∧ ∀ v, Extension Q s v → SameState v u := by
  obtain ⟨C,he,hf⟩ := chart_of_frame l h
  let cells : Bank I → X → X :=
    Sum.elim s.cell (fun j _ => C.axisPoint (code j : NativeCompletedScalarAlgebra.Scalar))
  let u : PointState X (Bank I) := ⟨s.e,s.f,cells⟩
  refine ⟨u,⟨rfl,rfl,fun _ _ => rfl,?_⟩,?_⟩
  · intro j x
    change NativeIncidencePlane.Numeral Q s.e s.f _ _
    rw [← he,← hf]
    exact (C.numeral _ _).mpr rfl
  · intro v hv
    refine ⟨hv.1,hv.2.1,?_⟩
    intro i x
    cases i with
    | inl i => exact hv.2.2.1 i x
    | inr j =>
      have hh := hv.2.2.2 j x
      rw [hv.1,hv.2.1,← he,← hf] at hh
      exact (C.numeral _ _).mp hh

theorem preserved {u v : PointState X (Bank I)} {r : Relabel Q Q} {k : X → X → X}
    (hr : Rotation Q u.e u.f r) (hs : Step Q sign u k v) :
    Archive Q u ↔ Archive Q v := by
  have hu := read_step hr hs
  constructor
  · intro ha j
    obtain ⟨a,p,h₁,h₂,h₃,h₄⟩ := ha j
    exact ⟨a,p,(hu _ _).mp h₁,(hu _ _).mp h₂,(hu _ _).mp h₃,h₄⟩
  · intro ha j
    obtain ⟨a,p,h₁,h₂,h₃,h₄⟩ := ha j
    exact ⟨a,p,(hu _ _).mpr h₁,(hu _ _).mpr h₂,(hu _ _).mpr h₃,h₄⟩

/-- Replay applies to any accepted proof numbers, even if the register
extension was produced by another method. -/
theorem replay {u : PointState X (Bank I)} {j : Task} (h : Filed Q u j) (i : Nat) :
    i ∈ (query j).2 ↔ ∀ V, Models V theory → Holds V (query j).1 → V i := by
  obtain ⟨_,_,_,_,_,hv⟩ := h
  exact raw_least ((verify_iff _ _ _).mp hv).2 i

theorem all_claims {u : PointState X (Bank I)} (ha : Archive Q u)
    {e f : Vec 2} (h : Frame orthogonal e f) (i : Fin 30) :
    i.val ∉ without i ∧ Holds (holds e f orthogonal) (without i) ∧ holds e f orthogonal i.val := by
  have ho : Holds (holds e f orthogonal) (without i) := by
    intro j hj
    exact (replay (ha (.inl .reverse)) j).mp (List.mem_range.mpr ((without_iff i j).mp hj).1)
      _ (valid _ _ _) ((reverse_iff _ _ _).mpr ⟨frame_admits h,rfl⟩)
  exact ⟨excluded i,ho,(replay (ha (.inr i)) i.val).mp (List.mem_range.mpr i.isLt)
    _ (valid _ _ _) ho⟩

#print axioms prepare
#print axioms all_claims
end Concise.NativeIncidenceDiagram.Book
