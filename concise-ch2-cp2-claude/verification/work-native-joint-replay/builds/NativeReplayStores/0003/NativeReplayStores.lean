import NativeReplayAlternatives
import NativeReplayPointCycle

/-! The only initial conditions on the additional cells are numeral
readings in the moving frame. The dimension and report are recovered.
Raw acceptance alone would not give uniqueness of the register contents. -/
set_option genInjectivity false
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
namespace Concise.NativeIncidenceDiagram.Journal
open NativeIncidenceClaims (fullBits)
open Replay (project)
variable {X I : Type} {Q R : X → X → Prop} {k j : X → X → X} {cells : I → X → X}
  {s t a g : Bool} {d : Description X} {q r : Nat → PointState X (JointBank I)}

def WrittenBooks (Q : X → X → Prop) (u : PointState X (JointBank I)) :=
  (∀ z, Reads Q u (.inl (.inr z)) (Book.code z)) ∧
    ∀ z, Reads Q u (.inr z) (codes z)

def Stores (k j : X → X → X) (cells : I → X → X) (Q : X → X → Prop)
    (s t : Bool) (q : Nat → PointState X (JointBank I)) :=
  PointRun k j (q 0).cell Q s t q ∧
    (∀ z x, (original (q 0)).cell z x=cells z x) ∧ WrittenBooks Q (q 0)

def describe (Q : X → X → Prop) (s t : Bool) (u : PointState X (JointBank I)) :
    Description X := ⟨2,Q,fullBits,u.e,u.f,s,t⟩

theorem Stores.records (h : Stores k j cells Q s t q) :
    Records k j cells (describe Q s t (q 0)) q := by
  have hq := h.1.runs
  have hb : Replay.Stored k j (project (q 0)).cell Q fullBits s t codes q :=
    ⟨hq,fun _ _ => rfl,h.2.2.2⟩
  have hp := hb.original
  exact ⟨⟨(compatible_iff Q).mp hq.compatible,hq.1,⟨rfl,rfl,h.2.1,h.2.2.1⟩,
    hp.2.2.2.1,hp.2.2.2.2.1,hp.2.2.2.2.2⟩,hb⟩

theorem Records.stores (h : Records k j cells d q) :
    Stores k j cells d.relation d.firstSign d.nextSign q :=
  ⟨h.2.1.points,h.1.2.2.1.2.2.1,h.1.2.2.1.2.2.2,h.2.2.2⟩

theorem Stores.unique (h : Stores k j cells Q s t q) (v : Stores k j cells R a g r) :
    Q=R ∧ s=a ∧ t=g ∧ q=r := by
  obtain ⟨he,hr⟩ := h.records.unique v.records
  exact ⟨congrArg Description.relation he,congrArg Description.firstSign he,
    congrArg Description.nextSign he,hr⟩

theorem Stores.written (h : Stores k j cells Q s t q) (n : Nat) : WrittenBooks Q (q n) := by
  induction n with
  | zero => exact h.2.2
  | succ n ih =>
    obtain ⟨l⟩ := (compatible_iff _).mp h.1.runs.compatible
    obtain ⟨_,_,hs⟩ := h.1.runs.2.2.2.2.2 n
    obtain ⟨_,hr⟩ := rotation_of_frame l hs.1
    exact ⟨fun z => (read_step hr hs _ _).mp (ih.1 z),fun z => (read_step hr hs _ _).mp (ih.2 z)⟩

theorem Stores.later (h : Stores k j cells Q s t q) (n : Nat) (b c : Bool) :
    ∃ u v, Stores u v (original (q n)).cell Q b c (fun m => q (n+m)) ∧
      PointPair u v ∧ Incidence u=Q ∧ Incidence v=Q := by
  obtain ⟨u,v,hp,hu,hk,hj⟩ := h.1.later n b c
  exact ⟨u,v,⟨hp,fun _ _ => rfl,h.written n⟩,hu,hk,hj⟩

theorem Stores.carries (h : Stores k j cells Q s t q) (n : Nat) : Carries Q (q n) :=
  h.records.carries n

theorem Stores.cycle (h : Stores k j cells Q s t q) (n : Nat) : PointCycle Q q n := by
  obtain ⟨_,hg⟩ := h.1.1
  obtain ⟨he,ha,hb,hc⟩ := h.1.runs.period n
  exact ⟨(h.carries n).laws.points hg.noBox,he,ha,hb,hc,h.1.later n⟩

#print axioms WrittenBooks
#print axioms Stores
#print axioms Stores.records
#print axioms Stores.unique
#print axioms Stores.later
#print axioms Stores.cycle
end Concise.NativeIncidenceDiagram.Journal
