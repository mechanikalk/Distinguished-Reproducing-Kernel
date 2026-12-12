import NativeStepStorage
import NativeStepDeletion

/-! Replay the actual registers at every instant. A missing address
is recovered with all the other addresses of its own book available.
Both interpretations use the same moving frame and imaginary mark. -/
set_option genInjectivity false
set_option maxHeartbeats 3000000
set_option maxRecDepth 15000
namespace Concise.NativeIncidenceDiagram.TransferBook
open NativeClosureProof
open NativeRelationSelection (orthogonal)
open Replay (project)
variable {X I : Type} {Q : X → X → Prop} {i : X} {u : PointState X (Bank I)}
  {k j : X → X → X} {cells : I → X → X} {q : Nat → PointState X (Bank I)} {s t : Bool}

def Filed (Q : X → X → Prop) (u : PointState X (Bank I)) := Replay.Checked rules query Q u

theorem Filed.replay (h : Filed Q u) (i : X) (t : Task)
    (hp : Holds (meaning Q u.e u.f i) (start t)) (n : Nat) (hn : n<18) :
    meaning Q u.e u.f i n :=
  (Replay.Checked.replay h t n).mp (List.mem_range.mpr hn) _ (sound_rules _ _ _ _) hp

def Realized (Q : X → X → Prop) (u : PointState X (Bank I)) (i : X) :=
  Filed Q u ∧ Journal.Realized Q (project u) i ∧ Repairs Q u.e u.f i ∧
  Holds (meaning Q u.e u.f i) basis ∧
  ∀ a : Fin 18, a.val ∉ omitOne a ∧ Holds (meaning Q u.e u.f i) (omitOne a) ∧
    meaning Q u.e u.f i a.val

theorem Filed.realized (h : Filed Q u) (g : Journal.Filed Q (project u))
    (p : Holds (meaning Q u.e u.f i) basis) : Realized Q u i := by
  have all := h.replay i none p
  have l : Journal.Live Q u.e u.f i := all 16 (by decide)
  have old := g.realized .point ((Journal.basis_iff .point).mpr l)
  have joint : Joint Q u.e u.f i :=
    ⟨l.1,(nonempty_iff.mpr (fun n => ⟨outside n,all n⟩)).1⟩
  refine ⟨h,old,repairs_iff.mpr joint,p,fun a => ?_⟩
  have hp : Holds (meaning Q u.e u.f i) (omitOne a) :=
    fun n hn => all n ((omit_iff a n).mp hn).1
  exact ⟨fun hm => ((omit_iff _ _).mp hm).2 rfl,hp,h.replay i (some a) hp a.val a.isLt⟩

theorem Realized.read (h : Realized Q u i) :
    Foundations Q u.e u.f ∧ IntegerSteps Q u.e u.f ∧ CodeAgreement Q u.e u.f ∧
    Journal.meaning Q u.e u.f i 26 ∧ Journal.meaning Q u.e u.f i 27 ∧
    Journal.meaning Q u.e u.f i 28 ∧ RadialSymmetry Q u.e := by
  have old := h.2.1.proves .point
  have new := h.1.replay i none h.2.2.2.1
  exact ⟨old 25 (by decide),new 12 (by decide),new 13 (by decide),old 26 (by decide),
    old 27 (by decide),old 28 (by decide),new 17 (by decide)⟩

def Carries (Q : X → X → Prop) (u : PointState X (Bank I)) :=
  ∃ a b, a≠b ∧ ∀ i, (Realized Q u i ↔ i=a ∨ i=b) ∧
    (Joint Q u.e u.f i ↔ Realized Q u i)

theorem Stores.carries (h : Stores k j cells Q s t q) (n : Nat) : Carries Q (q n) := by
  obtain ⟨a,b,hne,ho⟩ := h.journal.carries n
  have prev := ((ho a).mpr (.inl rfl)).1
  have equiv (z) : Joint Q (q n).e (q n).f z ↔ Realized Q (q n) z :=
    ⟨fun hj => Filed.realized (h.checked n) prev (basis_iff.mpr (joint_ground.mp hj)),
      fun r => repairs_iff.mp r.2.2.1⟩
  refine ⟨a,b,hne,fun z => ⟨⟨fun r => (ho z).mp r.2.1,fun g => ?_⟩,equiv z⟩⟩
  have p := Journal.live_point.mp ((ho z).mpr g).2.1
  exact (equiv z).mp (joint_ground.mpr (motion_iff.mpr p))

def ThreeBooks (l : Relabel (@orthogonal 2) Q) (q : Nat → PointState X (Bank I)) (n : Nat) :=
  Journal.BothBooks l (fun m => project (q m)) n ∧ PointCycle Q q n ∧ Carries Q (q n) ∧
  (∀ z, Reads Q (q n) (.inr z) (codes z)) ∧
  (∀ a b, ∃ v w, Stores v w (original (q n)).cell Q a b (fun m => q (n+m)) ∧
    ReturnPair v w ∧ Incidence v=Q ∧ Incidence w=Q)

theorem Stores.books (h : Stores k j cells Q s t q) (l : Relabel (@orthogonal 2) Q)
    (n : Nat) : ThreeBooks l q n := by
  refine ⟨h.journal.both l n,h.cycle n,h.carries n,h.stored.reads n,fun a b => ?_⟩
  obtain ⟨v,w,hs,hp,hv,hw⟩ := h.later n a b
  exact ⟨v,w,hs,(return_point _ _).mpr hp,hv,hw⟩

#print axioms Filed.replay
#print axioms Filed.realized
#print axioms Realized.read
#print axioms Stores.carries
#print axioms Stores.books
end Concise.NativeIncidenceDiagram.TransferBook
