import NativeCheckerRepair
import NativeCheckerReach

/-! The point calculus has a direct semantics ranging over assignments
to points. Include this justification and the numbered comparison in
the meaning of each checker address. -/
set_option genInjectivity false
set_option maxHeartbeats 3200000
set_option maxRecDepth 14000
namespace Concise.NativeIncidenceDiagram.LocalBook.PointCheck
open NativeIncidencePlane (Origin Radial Plus Numeral Both EitherBit)
open NativeClosureProof (Table Rule Question Proof)
variable {X : Type} {Q : X → X → Prop} {e f i o x y z : X}

open NativeClosureProof (Interpretation Holds)

def Criterion (Q : X → X → Prop) (e f : X) :=
  ∀ T : Program X, RadialProgram Q e T →
  ∀ xs, Within Q e xs → ∀ ys, (∃ ks, Accept Q e f T xs ys ks) ↔
    ∀ V : X → Prop, (∀ r, r ∈ T → (∀ x, x ∈ r.1 → V x) → V r.2) →
      (∀ x, x ∈ xs → V x) → ∀ y, y ∈ ys → V y

theorem criterion (h : Pressure Q e f i) : Criterion Q e f :=
  fun _ rs _ xs ys => point_iff h.moves h.reflection h.projection rs xs ys

def meaning (Q : X → X → Prop) (e f i : X) : Interpretation := fun j =>
  strengthened Q e f i j ∧ ∀ n, j=(levels Q e f i n).count → Criterion Q e f

theorem comparable (j : Nat) : meaning Q e f i j ↔ strengthened Q e f i j := by
  refine ⟨And.left,fun g => ⟨g,?_⟩⟩
  intro n eq
  exact criterion (pressure_iff.mpr ((assertion n).mp (eq ▸ g)).1.original)

theorem unchanged (j : Nat) : meaning Q e f i j ↔ unionMeaning Q e f i j :=
  (comparable j).trans (agree j)

theorem fixed_iff :
    InfiniteEquation (meaning Q e f i) ↔ Pressure Q e f i :=
  Iff.trans ⟨move_support comparable,move_support fun j => (comparable j).symm⟩ geometric_iff

theorem certificate_at (n : Nat) :
    let s := levels Q e f i n
    meaning Q e f i s.count ↔ s.assertion Q e f i ∧ Verified Q e f s.table ∧ Criterion Q e f :=
  ⟨fun h => ⟨((assertion n).mp h.1).1,((assertion n).mp h.1).2,h.2 n rfl⟩,
    fun h => (comparable _).mpr ((assertion n).mpr ⟨h.1,h.2.1⟩)⟩

theorem transport_repair {V W : Interpretation} {T : Table} {r : Rule} (g : ∀ j, V j ↔ W j)
    (a : Repair Q e f V T r) : Repair Q e f W T r := by
  obtain ⟨u,us,z,k,enc,line,miss,ins,valid,ok⟩ := a.executed
  have move (x : X) : names Q e f V x ↔ names Q e f W x :=
    ⟨fun ⟨j,t,h⟩ => ⟨j,t,(g j).mp h⟩,fun ⟨j,t,h⟩ => ⟨j,t,(g j).mpr h⟩⟩
  exact ⟨a.verifiedTable,u,us,z,k,enc,line,miss,fun _ m => (move _).mp (ins _ m),
    fun s m p => (move _).mp (valid s m (fun _ t => (move _).mpr (p _ t))),ok⟩

/-- This implication has no hypothesis that the geometry already satisfies
the support equation. All input addresses are strictly below the output. -/
theorem fold (n : Nat) :
    let s := levels Q e f i n
    let t := levels Q e f i n.succ
    Holds (meaning Q e f i) (Before s.count) →
      Repair Q e f (meaning Q e f i) t.table (Before s.count,s.count) ∧
      meaning Q e f i s.count := by
  intro s t prior
  obtain ⟨proof,cert,v⟩ := restore (Q:=Q) (e:=e) (f:=f) (i:=i) n
    (fun _ m => (comparable _).mp (prior _ m))
  have ground := pressure_iff.mpr cert.original
  have act := transport_repair (W:=meaning Q e f i) (fun j => (comparable j).symm) proof
  exact ⟨act,act.conclusion ground⟩

theorem feedback (u : InfiniteEquation (meaning Q e f i)) :
    Membership Q e f i ∧ Criterion Q e f ∧
    ∀ r, Listed r → ∃ n, Repair Q e f (meaning Q e f i) (levels Q e f i n).table r ∧
      meaning Q e f i (levels Q e f i n).count := by
  have g := fixed_iff.mp u
  refine ⟨(pressure_iff.mp g).membership,criterion g,?_⟩
  intro r hr
  obtain ⟨n,act,c⟩ := every_instruction (geometric_iff.mpr g) hr
  exact ⟨n,transport_repair (fun j => (comparable j).symm) act,(comparable _).mpr c⟩

#print axioms criterion
#print axioms unchanged
#print axioms fixed_iff
#print axioms certificate_at
#print axioms fold
#print axioms feedback
end Concise.NativeIncidenceDiagram.LocalBook.PointCheck
