import NativeLookupPosition

/-! Test six of the original entries by their positions in a drawing.
No correctness condition about the checker or its equality signal is
part of these six tests. -/
set_option genInjectivity false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Axis
open NativeIncidencePlane (Numeral Origin)
variable {X : Type} {Q : X → X → Prop} {e f i a b x y k : X} {n j : Nat}

/-- Only the originals at 2 through 6, and 16. -/
def Selected (j : Nat) := (2 ≤ j ∧ j ≤ 6) ∨ j = 16

def Six (Q : X → X → Prop) (e f i a : X) :=
  ∀ j, Selected j → ∀ k x, Locate Q e f a k x → Numeral Q e f j x → meaning Q e f i j

theorem selected_bound (s : Selected j) : j < 17 := by
  rcases s with ⟨_,le⟩|rfl
  · exact Nat.lt_of_le_of_lt le (by decide)
  · exact Nat.lt_succ_self _

theorem byLocation_six (ins : ByLocation Q e f (Statement Q e f i) a) :
    Six Q e f i a := by
  intro j s k x loc key
  have lt := selected_bound s
  have prev := (ins k x loc).read.2 j key
  exact (old_reading lt).mp ((union_initial (Nat.lt_trans lt (by decide))).mp
    ((PointCheck.unchanged j).mp prev))

theorem Six.read (h : Six Q e f i a) (p : Pack Q e f (Before n) a) (size : 17 ≤ n)
    (j : Nat) (s : Selected j) : meaning Q e f i j := by
  obtain ⟨x,k,key,loc⟩ := visible p (Nat.lt_of_lt_of_le (selected_bound s) size)
  exact h j s k x loc key

/-- The joint implication uses only the geometric readings and coverage.
It does not use the checker, any of its consequences or any solution. -/
theorem Six.pressure (h : Six Q e f i a) (p : Pack Q e f (Before n) a) (size : 17 ≤ n) :
    Pressure Q e f i := by
  have src := h.read p size
  have point : PointGround Q e f i := src 16 (.inr rfl)
  have moves : PencilMoves Q e f :=
    ⟨point.grid,src 2 (.inl (by decide)),src 3 (.inl (by decide)),src 4 (.inl (by decide))⟩
  exact ⟨fun _ => point.grid,fun _ => ⟨point.noBox,point.limits⟩,
    fun _ => ⟨moves,src 5 (.inl (by decide)),src 6 (.inl (by decide))⟩⟩

theorem pressure_six (h : Pressure Q e f i) (a : X) : Six Q e f i a := by
  intro j s _ _ _ _
  have lt := selected_bound s
  exact (old_reading lt).mp (h.twenty j (Nat.lt_trans lt (by decide)))

theorem six_iff (p : Pack Q e f (Before n) a) (size : 17 ≤ n) :
    Six Q e f i a ↔ Pressure Q e f i :=
  ⟨fun h => h.pressure p size,fun h => pressure_six h a⟩

theorem byLocation_pressure (p : Pack Q e f (Before n) a) (size : 17 ≤ n) :
    ByLocation Q e f (Statement Q e f i) a ↔ Pressure Q e f i := by
  refine ⟨fun g => (byLocation_six g).pressure p size,?_⟩
  intro g
  have sol := solution_iff.mpr g
  exact (byLocation_iff sol.frame _ _).mpr (fun x seen =>
    (sol.values x).mpr (hit_mark sol.frame seen))

/-- Both the missing base laws and ordinary signal-based truth follow.
No claim about signal-based truth alone on malformed geometries is needed. -/
theorem recover_inputs (p : Pack Q e f (Before (levels Q e f i n).count) a) :
    Six Q e f i a ↔ Bare Q e f i ∧ Holds Q e f (Statement Q e f i) a := by
  have bound : 17 ≤ (levels Q e f i n).count :=
    Nat.le_trans (by decide : 17 ≤ 20) (count_lower Q e f i n).1
  apply (six_iff p bound).trans
  constructor
  · intro g
    have bare : Bare Q e f i := ⟨g.no_box,g.moves,g.reflection,g.projection⟩
    exact ⟨bare,(inputs_iff bare n p).mpr g⟩
  · exact fun ⟨bare,ins⟩ => (inputs_iff bare n p).mp ins

#print axioms Six
#print axioms byLocation_six
#print axioms Six.read
#print axioms Six.pressure
#print axioms pressure_six
#print axioms six_iff
#print axioms byLocation_pressure
#print axioms recover_inputs
end Concise.NativeIncidenceDiagram.LocalBook.Axis
