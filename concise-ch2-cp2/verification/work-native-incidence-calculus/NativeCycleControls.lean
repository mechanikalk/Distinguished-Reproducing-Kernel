import NativeIncidenceClosure
import NativeGateUpdate

/-! Simultaneous Boolean updating without any seeds has distinct fixed
points. The three trace facts already support one another without
triggering the whole system. These are assignments of bits to claims. -/
set_option genInjectivity false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
namespace Concise.NativeIncidenceClaims
open NativeClosureProof NativeGateUpdate

/-- Closure prevents new bits. Support of each listed bit prevents losses. -/
theorem fixed_from_support (T : Table) (xs : List Nat) (b : Nat → Bool)
    (hb : ∀ i, b i=true ↔ i ∈ xs) (hc : closed T xs=true)
    (hs : xs.all (update T [] b)=true) : update T [] b=b := by
  funext i
  apply Bool.eq_iff_iff.mpr
  rw [hb]
  constructor
  · intro h
    simp only [update,List.not_mem_nil,decide_false,Bool.false_or,List.any_eq_true,
      Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
    obtain ⟨r,hr,rfl,hp⟩ := h
    exact (closed_iff T xs).mp hc r hr (fun j hj => (hb j).mp (hp j hj))
  · exact List.all_eq_true.mp hs i

def emptyBits (_ : Nat) : Bool := false
def smallBits (i : Nat) : Bool := decide (i ∈ [couplingZero,balancedPair,balancedTrace])
def fullBits (i : Nat) : Bool := decide (i<30)

theorem small_true (i : Nat) : smallBits i=true ↔ i=7 ∨ i=9 ∨ i=10 := by
  simp [smallBits,couplingZero,balancedPair,balancedTrace]

theorem full_true (i : Nat) : fullBits i=true ↔ i<30 := by simp [fullBits]

theorem empty_fixed : update theory [] emptyBits=emptyBits :=
  fixed_from_support theory [] emptyBits (by simp [emptyBits]) (by decide) (by decide)

theorem small_fixed : update theory [] smallBits=smallBits :=
  fixed_from_support theory [7,9,10] smallBits (by simp [small_true]) (by decide) (by decide)

theorem full_fixed : update theory [] fullBits=fullBits :=
  fixed_from_support theory (List.range 30) fullBits (by simp [full_true]) (by decide) (by decide)

theorem fixed_distinct : emptyBits≠smallBits ∧ emptyBits≠fullBits ∧ smallBits≠fullBits :=
  ⟨fun h => Bool.noConfusion (congrFun h 7),fun h => Bool.noConfusion (congrFun h 0),
    fun h => Bool.noConfusion (congrFun h 0)⟩

end Concise.NativeIncidenceClaims
