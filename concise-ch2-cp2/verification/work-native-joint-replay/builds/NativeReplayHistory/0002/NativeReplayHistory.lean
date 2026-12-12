import NativeReplayClosure

/-! Two proof archives on the same state. The older registers really are
the projection, so the two archives do not select independent histories. -/
set_option genInjectivity false
set_option maxHeartbeats 2700000
set_option maxRecDepth 14000
namespace Concise.NativeIncidenceDiagram.Journal
open NativeRelationSelection (orthogonal)
open NativeIncidenceClaims (fullBits)
open Replay (Stored project store)
variable {X I : Type} {Q : X → X → Prop} {e f i : X}
  {k j : X → X → X} {cells : I → X → X} {d c : Description X}

def Carries (Q : X → X → Prop) (u : PointState X (Bank I)) :=
  ∃ a b, a≠b ∧ ∀ i, Realized Q u i ↔ i=a ∨ i=b

theorem Filed.carries {u : PointState X (Bank I)} (h : Filed Q u)
    (l : Relabel (@orthogonal 2) Q) (hf : Frame Q u.e u.f) : Carries Q u := by
  obtain ⟨a,b,hab,hu⟩ := two_orientations l hf
  have hb := (l.plane.mp ((plane_iff _).mpr rfl)).2
  refine ⟨a,b,hab,fun i => ?_⟩
  rw [← hu i]
  refine ⟨fun hr => (ground_calibrates.mp (live_iff.mp hr.2.1)).2,fun hc => ?_⟩
  have hg : Ground Q u.e u.f i := ground_calibrates.mpr ⟨hb,hc⟩
  exact h.realized .drawing (basis_drawing.mpr hg)

theorem Carries.laws {u : PointState X (Bank I)} (h : Carries Q u) :
    Foundations Q u.e u.f := by
  obtain ⟨a,_,_,ha⟩ := h
  exact ((ha a).mpr (.inl rfl)).foundations

abbrev JointBank (I : Type) := Bank (Book.Bank I)

def original (u : PointState X (JointBank I)) : PointState X I := Book.project (project u)

def Records (k j : X → X → X) (cells : I → X → X) (d : Description X)
    (q : Nat → PointState X (JointBank I)) :=
  Solves k j cells d (fun n => project (q n)) ∧
    Stored k j (project (q 0)).cell d.relation d.report d.firstSign d.nextSign codes q

variable {q r : Nat → PointState X (JointBank I)}

theorem extend {p : Nat → PointState X (Book.Bank I)} (hp : Solves k j cells d p) :
    ∃ q, Records k j cells d q ∧ ∀ n, project (q n)=p n := by
  obtain ⟨q,hq,hp',_⟩ := store hp.runs codes
  have eq : (fun n => project (q n))=p := funext fun n => (hp' n).1
  refine ⟨q,⟨?_,?_⟩,fun n => (hp' n).1⟩
  · rw [eq]
    exact hp
  · rw [(hp' 0).1]
    exact hq

theorem Records.unique (h : Records k j cells d q) (u : Records k j cells c r) :
    d=c ∧ q=r := by
  obtain ⟨rfl,he⟩ := h.1.unique u.1
  have ht := u.2
  have h0 : project (q 0)=project (r 0) := congrFun he 0
  rw [← h0] at ht
  exact ⟨rfl,(h.2.unique ht).2.2.2.2⟩

theorem Records.carries (h : Records k j cells d q) (n : Nat) :
    Carries d.relation (q n) := by
  obtain ⟨l⟩ := (compatible_iff _).mp h.2.1.compatible
  obtain ⟨_,_,hs⟩ := h.2.1.2.2.2.2.2 n
  have hf : Filed d.relation (q n) := Replay.Stored.checked h.2 accepted n
  exact hf.carries l hs.1

theorem Records.source (h : Records k j cells d q) :
    Runs k j cells d.relation d.report d.firstSign d.nextSign (fun n => original (q n)) :=
  h.1.original

theorem Records.projects (h : Records k j cells d q)
    {R : X → X → Prop} {b : Nat → Bool} {s t : Bool} {p : Nat → PointState X I}
    (hp : Runs k j cells R b s t p) (n : Nat) : original (q n)=p n :=
  h.1.projects hp n

/-- The first conjunct comes through replay of the point-basis proof. -/
theorem Records.returns (h : Records k j cells d q) (n : Nat) : Returns d.relation q n := by
  obtain ⟨e,a,b,c⟩ := h.2.1.period n
  refine ⟨(h.carries n).laws,e,a,b,c,?_⟩
  rw [← h.1.fits.decoded.2.2.1]
  exact h.2.1.later n

#print axioms Filed.carries
#print axioms extend
#print axioms Records.unique
#print axioms Records.carries
#print axioms Records.projects
#print axioms Records.returns
end Concise.NativeIncidenceDiagram.Journal
