import PrimeTraceAdaptive
import PrimeTraceTreeBudget

/-!
# Local steps for higher-mode splitting

A large child can certify the parent by itself. If both children are
small, prove both and pass their primes to the growing-order test.
Every result records a trial and split allowance as well as the cost
of children and the selected order search.
-/

namespace CompactDualSpectrum

def TraceNodeSpec (n : ℕ) (w : Option Bool × ℕ) : Prop :=
  (∀ b, w.1 = some b → (b = true ↔ n.Prime)) ∧ w.2 ≤ 800000 * aksBits n ^ 5

/-- Certify n using a complete list, with child work already charged. -/
def traceFullStep (n : ℕ) (qs : List ℕ) (prior : ℕ) : Option Bool × ℕ :=
  let s := traceDiscovery n qs
  (some s.accepts, 8*aksBits n^4 +
    (s.probes + 3*qs.length*s.scans)*(2*n.log2+1)*aksBits n^2 + prior)

theorem traceFullStep_spec {n prior : ℕ} {qs : List ℕ} (hn : 5 ≤ n)
    (hprod : qs.prod = n-1) (hq : ∀ q ∈ qs, Nat.Prime q)
    (hb : 8*aksBits n^4 + 8198*aksBits n^5 + prior ≤ 800000*aksBits n^5) :
    TraceNodeSpec n (traceFullStep n qs prior) := by
  have h := trace_discovery_bounded hn hprod hq
  constructor
  · intro b h'
    obtain rfl := Option.some.inj h'
    exact h.1
  · exact (Nat.add_le_add_right (Nat.add_le_add_left h.2.2 (8*aksBits n^4)) prior).trans hb

def traceOneStep (n m q : ℕ) (qs : List ℕ) (child : Option Bool × ℕ) :
    Option Bool × ℕ :=
  if child.1 = some true then
    let w := traceAtNode n m q (q :: qs)
    (some w.1, 8*aksBits n^4 + w.2 + child.2)
  else (none, 8*aksBits n^4 + child.2)

/-- A single large factor q licenses ignoring the factorization of m.
A smaller q requires the other factors as well. -/
theorem traceOneStep_spec {n m q : ℕ} {qs : List ℕ} {child : Option Bool × ℕ}
    (hn : 5 ≤ n) (hm : 2 ≤ m) (hu : 1 ≤ q) (he : m*q=n-1)
    (hsmall : q ≤ n.sqrt → qs.prod = m ∧ ∀ p ∈ qs, Nat.Prime p)
    (hc : TraceNodeSpec q child) :
    TraceNodeSpec n (traceOneStep n m q qs child) := by
  have hb := traceTree_one hn hm hu he
  have hw := hc.2
  rw [traceOneStep]
  split
  · next hit =>
    have hp := (hc.1 _ hit).mp rfl
    dsimp only [traceAtNode]
    by_cases hs : n.sqrt < q
    · rw [if_pos hs] at hb ⊢
      constructor
      · intro b hb'
        obtain rfl := Option.some.inj hb'
        exact traceLarge_iff hn he hp hs
      · exact (Nat.add_le_add (Nat.add_le_add_left (traceLargeWork_le ..) _) hw).trans hb
    · rw [if_neg hs] at hb ⊢
      obtain ⟨hprod,hq⟩ := hsmall (le_of_not_gt hs)
      have he' : (q::qs).prod = n-1 := by rw [List.prod_cons, hprod, mul_comm, he]
      exact traceFullStep_spec hn he' (List.forall_mem_cons.mpr ⟨hp,hq⟩)
        ((Nat.add_le_add_left hw _).trans hb)
  · exact ⟨by simp, (Nat.add_le_add (Nat.le_add_right _ _) hw).trans hb⟩

def traceTwoStep (n u v : ℕ) (qs : List ℕ) (x y : Option Bool × ℕ) : Option Bool × ℕ :=
  if x.1 = some true ∧ y.1 = some true then traceFullStep n (u :: v :: qs) (x.2 + y.2)
  else (none, 8*aksBits n^4 + x.2 + y.2)

theorem traceTwoStep_spec {n u v : ℕ} {qs : List ℕ} {x y : Option Bool × ℕ}
    (hn : 5 ≤ n) (hu : u ≤ n.sqrt) (hv : v ≤ n.sqrt)
    (he : qs.prod*(u*v)=n-1) (hq : ∀ p ∈ qs, Nat.Prime p)
    (hx : TraceNodeSpec u x) (hy : TraceNodeSpec v y) :
    TraceNodeSpec n (traceTwoStep n u v qs x y) := by
  have hb := traceTree_two hn hu hv
  have hw := hx.2
  have hz := hy.2
  rw [traceTwoStep]
  split
  · next hit =>
    have hup := (hx.1 _ hit.1).mp rfl
    have hvp := (hy.1 _ hit.2).mp rfl
    have hprod : (u :: v :: qs).prod = n-1 := by
      rw [List.prod_cons, List.prod_cons, ← mul_assoc, mul_comm, he]
    exact traceFullStep_spec hn hprod (List.forall_mem_cons.mpr
      ⟨hup,List.forall_mem_cons.mpr ⟨hvp,hq⟩⟩) (by omega)
  · exact ⟨by simp, by dsimp only; omega⟩

end CompactDualSpectrum

#print axioms CompactDualSpectrum.traceFullStep_spec
#print axioms CompactDualSpectrum.traceOneStep_spec
#print axioms CompactDualSpectrum.traceTwoStep_spec
