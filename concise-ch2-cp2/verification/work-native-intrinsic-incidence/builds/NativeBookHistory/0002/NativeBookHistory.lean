import NativePointOrbit
import NativePointBook

/-! The proof registers move with the state. Preparation fixes their
values by arithmetic in the chosen frame and leaves all original
registers free. Projection commutes with every step, on either sign. -/
set_option genInjectivity false
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
namespace Concise.NativeIncidenceDiagram.Book
open NativeRelationSelection (orthogonal)
open NativeSelection (Vec)
open NativeIncidenceClaims (holds)
open NativeClaimRecovery (without)
variable {X I : Type} {Q : X → X → Prop} {sign : Bool}

def project (u : PointState X (Bank I)) : PointState X I :=
  ⟨u.e,u.f,fun i => u.cell (.inl i)⟩

theorem project_step {u v : PointState X (Bank I)} {k : X → X → X}
    (h : Step Q sign u k v) : Step Q sign (project u) k (project v) :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,fun i => h.2.2.2.2 (.inl i)⟩

variable (l : Relabel (@orthogonal 2) Q) (s : PointState X I) (h : Ready Q s)

theorem preserved_at (u : PointState X (Bank I)) (hu : Ready Q u) (t : Nat) :
    Archive Q u ↔ Archive Q (orbit l u hu t) := by
  induction t with
  | zero => exact Iff.rfl
  | succ t ih =>
    obtain ⟨k,hs,_⟩ := orbit_step l u hu t true
    exact ih.trans (preserved (orbit_rotation l u hu t) hs)

include h in
theorem projection (u : PointState X (Bank I)) (hu : Ready Q u)
    (ext : Extension Q s u) (t : Nat) :
    SameState (project (orbit l u hu t)) (orbit l s h t) := by
  apply history_unique l s h (fun n => project (orbit l u hu n)) ⟨ext.1,ext.2.1,ext.2.2.1⟩
  intro n
  obtain ⟨k,hs,_⟩ := orbit_step l u hu n true
  exact ⟨true,k,project_step hs⟩

/-- Relate the proof numbers to the actual current frame, after
transport back along the same incidence bijection. -/
def Realizes (l : Relabel (@orthogonal 2) Q) (u : PointState X (Bank I)) : Prop :=
  Archive Q u ∧ ∃ e f : Vec 2, l.send e=u.e ∧ l.send f=u.f ∧ Frame orthogonal e f ∧
    ∀ i : Fin 30, i.val ∉ without i ∧
      NativeClosureProof.Holds (holds e f orthogonal) (without i) ∧ holds e f orthogonal i.val

theorem realizes (u : PointState X (Bank I)) (hu : Ready Q u) (ha : Archive Q u) :
    Realizes l u := by
  obtain ⟨e,he⟩ := l.onto u.e
  obtain ⟨f,hf⟩ := l.onto u.f
  have hh := (l.frame e f).mpr (by rw [he,hf]; exact hu)
  exact ⟨ha,e,f,he,hf,hh,all_claims ha hh⟩

include h in
theorem history :
    ∃ u, Extension Q s u ∧ (∀ v, Extension Q s v → SameState v u) ∧
      ∃ hu : Ready Q u, ∀ t,
        SameState (project (orbit l u hu t)) (orbit l s h t) ∧
        Realizes l (orbit l u hu t) ∧
        ∀ sign, ∃ k, Step Q sign (orbit l u hu t) k (orbit l u hu (t+1)) ∧
          Readout Q (orbit l u hu t).e (orbit l u hu t).f sign k := by
  obtain ⟨u,he,uniq⟩ := prepare l s h
  have hu : Ready Q u := by
    unfold Ready
    rw [he.1,he.2.1]
    exact h
  refine ⟨u,he,uniq,hu,fun t => ⟨projection l s h u hu he t,?_,orbit_step l u hu t⟩⟩
  exact realizes l _ (orbit_ready l u hu t) ((preserved_at l u hu t).mp (prepared he))

#print axioms project_step
#print axioms history
end Concise.NativeIncidenceDiagram.Book
