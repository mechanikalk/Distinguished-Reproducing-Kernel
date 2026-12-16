import NativeCheckerReturn
import NativeCheckerGates

/-! Transport the validity of the actual instructions to the points.
A successful point execution then recovers the assertion through
direct semantic preservation. -/
set_option genInjectivity false
set_option maxHeartbeats 3200000
set_option maxRecDepth 14000
namespace Concise.NativeIncidenceDiagram.LocalBook.PointCheck
open NativeIncidencePlane (Origin Radial Plus Numeral Both EitherBit)
open NativeClosureProof (Table Rule Question Proof)
variable {X : Type} {Q : X → X → Prop} {e f i o x y z : X}

open NativeClosureProof (Interpretation Holds Models Valid)

structure Repair (Q : X → X → Prop) (e f : X) (V : Interpretation)
    (T : Table) (r : Rule) : Prop where
  verifiedTable : Verified Q e f T
  executed : ∃ U us z k,
    Encoded Q e f T U ∧ Line Q e f r (us,z) ∧ z ∉ us ∧
    (∀ u, u ∈ us → names Q e f V u) ∧
    (∀ s, s ∈ U → (∀ u, u ∈ s.1 → names Q e f V u) → names Q e f V s.2) ∧
    Accept Q e f U us [z] [k]

theorem repair (h : Three Q e f i) {V : Interpretation} {T : Table} {r : Rule}
    (m : Models V T) (hr : r ∈ T) (missing : r.2 ∉ r.1) (ins : Holds V r.1) :
    Repair Q e f V T r := by
  obtain ⟨U,enc⟩ := program h T
  obtain ⟨us,a⟩ := code h r.1
  obtain ⟨z,b⟩ := number h r.2
  obtain ⟨j,hj⟩ := LocalCheck.single hr
  obtain ⟨k,key⟩ := number h j
  exact ⟨verified h T, U,us,z,k,enc,⟨a,b⟩,name_missing h a b missing,
    (names_hold h a).mpr ins,names_valid h enc m,
    (accepts_iff h enc a (.cons b .nil) (.cons key .nil)).mpr hj⟩

theorem Repair.conclusion (h : Pressure Q e f i) {V : Interpretation} {T : Table} {r : Rule}
    (proof : Repair Q e f V T r) : V r.2 := by
  obtain ⟨U,us,z,k,_,line,_,ins,good,step⟩ := proof.executed
  have g := direct_sound h step _ good ins z (.head _)
  exact (name_iff h.three line.2).mp g

theorem table_model (u : InfiniteEquation (strengthened Q e f i)) (n : Nat) :
    Models (strengthened Q e f i) (levels Q e f i n).table :=
  fun r hr g => (u r.2).mpr ⟨r,(listed_iff Q e f i).mpr ⟨n,hr⟩,rfl,g⟩

theorem every_instruction (u : InfiniteEquation (strengthened Q e f i)) {r : Rule} (hr : Listed r) :
    ∃ n, Repair Q e f (strengthened Q e f i) (levels Q e f i n).table r ∧
      strengthened Q e f i (levels Q e f i n).count := by
  obtain ⟨n,hg⟩ := (listed_iff Q e f i).mp hr
  have h := (geometric_iff.mp u).three
  have all (k : Nat) := (agree k).mpr (union_complete.mpr h k)
  exact ⟨n,repair h (table_model u n) hg (listed_proper hr) (fun _ _ => all _),all _⟩

/-- Prove the validity of the added rule without assuming a solution.
The prior addresses suffice, including when the conclusion is the
certificate for an earlier checker. -/
theorem restore (n : Nat) :
    let s := levels Q e f i n
    let t := levels Q e f i n.succ
    Holds (strengthened Q e f i) (Before s.count) →
      Repair Q e f (strengthened Q e f i) t.table (Before s.count,s.count) ∧
      s.assertion Q e f i ∧ Verified Q e f s.table := by
  intro s t prior
  have h : Three Q e f i := (adequate Q e f i n).full.mpr (fun j hj =>
    (union_agree hj).mp ((agree j).mp (prior _ (before_iff.mpr hj))))
  have g := pressure_iff.mpr h
  have hr : (Before s.count,s.count) ∈ t.table := List.mem_append_right _ (.head _)
  have m : Models (strengthened Q e f i) t.table := by
    intro a ha _
    have lt := (adequate Q e f i n.succ).index.bound _ ha
    exact (agree _).mpr ((union_agree lt).mpr ((adequate Q e f i n.succ).full.mp h _ lt))
  have act := repair h m hr
    ((adequate Q e f i n.succ).index.proper _ hr) prior
  exact ⟨act,(assertion n).mp (act.conclusion g)⟩

#print axioms Repair.conclusion
#print axioms every_instruction
#print axioms restore
end Concise.NativeIncidenceDiagram.LocalBook.PointCheck
