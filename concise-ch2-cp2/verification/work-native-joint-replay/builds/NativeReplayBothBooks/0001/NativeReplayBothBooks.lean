import NativeReplaySelection

/-! The two archives and the ordinary cells move together. Every
suffix again solves the same problem on the transported original cells.
The projected run is exactly the one without either archive. -/
set_option genInjectivity false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.Journal
open NativeRelationSelection (orthogonal)
open NativeIncidenceClaims (fullBits)
open Replay (project)

variable {X I : Type} {Q : X → X → Prop} {k j : X → X → X} {cells : I → X → X}
  {s t : Bool} {q : Nat → PointState X (JointBank I)}

def BothBooks (l : Relabel (@orthogonal 2) Q) (q : Nat → PointState X (JointBank I)) (n : Nat) :=
  Book.Realizes l (project (q n)) ∧ Carries Q (q n) ∧ WrittenBooks Q (q n) ∧
  PointCycle Q q n ∧ PointCycle Q (fun m => original (q m)) n ∧
  ∀ b c, ∃ u v, Stores u v (original (q n)).cell Q b c (fun m => q (n+m)) ∧
    SelfSupporting u v ∧ Incidence u=Q ∧ Incidence v=Q

theorem Stores.both (h : Stores k j cells Q s t q) (l : Relabel (@orthogonal 2) Q)
    (n : Nat) : BothBooks l q n := by
  have hw := h.written n
  have hb : Book.Extension Q (original (q n)) (project (q n)) :=
    ⟨rfl,rfl,fun _ _ => rfl,hw.1⟩
  obtain ⟨_,_,hs⟩ := h.1.runs.2.2.2.2.2 n
  have old := Book.realizes l (project (q n)) hs.1 (Book.prepared hb)
  refine ⟨old,h.carries n,hw,h.cycle n,h.records.source.points.cycle n,?_⟩
  intro b c
  obtain ⟨u,v,hu,hp,hk,hj⟩ := h.later n b c
  exact ⟨u,v,hu,(support_iff _ _).mpr hp,hk,hj⟩

/-- The code generator makes the proof registers canonical. No initial
proof, labeling, matching report, sign or dimension is an argument. -/
theorem journal_solution (k j : X → X → X) (cells : I → X → X) :
    PointPair k j ↔
    ∃ s t q, Stores k j cells (Incidence k) s t q ∧
      (∀ R a g r, Stores k j cells R a g r → R=Incidence k ∧ a=s ∧ g=t ∧ r=q) ∧
      (Negative k ↔ s=false) ∧ (Negative j ↔ t=false) ∧
      (∀ b, Report (Incidence k) b ↔ b=fullBits) ∧
      (∀ m, Relabel (@orthogonal m) (Incidence k) → m=2) ∧
      PointRun k j cells (Incidence k) s t (fun n => original (q n)) ∧
      ∃ l : Relabel (@orthogonal 2) (Incidence k), ∀ n, BothBooks l q n := by
  constructor
  · intro h
    obtain ⟨d,p,hp,_,_,hd,_⟩ := (polar_solution k j cells).mp ((point_pair_iff k j).mp h)
    obtain ⟨q,hq,_⟩ := extend hp
    have hw := hq.stores
    rw [hd] at hw
    have hv := hw.1.observed
    obtain ⟨l⟩ := (compatible_iff _).mp hw.1.runs.compatible
    obtain ⟨a,_,_,ha⟩ := hw.carries 0
    have hr := (ha a).mpr (.inl rfl)
    exact ⟨_,_,_,hw,fun _ _ _ _ g => g.unique hw,hv.2.2.2.1,hv.2.2.2.2,
      hr.proves .point 20 (by decide),hr.proves .drawing 29 (by decide),
      hw.records.source.points,l,hw.both l⟩
  · rintro ⟨_,_,_,h,_⟩
    exact h.1.observed.1

theorem supporting_solution (k j : X → X → X) (cells : I → X → X) :
    SelfSupporting k j ↔
    ∃ Q s t q, Stores k j cells Q s t q ∧ ∃ l : Relabel (@orthogonal 2) Q, ∀ n, BothBooks l q n := by
  rw [support_iff]
  constructor
  · intro h
    obtain ⟨s,t,q,w,_,_,_,_,_,_,hboth⟩ := (journal_solution k j cells).mp h
    exact ⟨_,_,_,_,w,hboth⟩
  · rintro ⟨_,_,_,_,h,_⟩
    exact h.1.observed.1

#print axioms Stores.both
#print axioms journal_solution
#print axioms supporting_solution
end Concise.NativeIncidenceDiagram.Journal
