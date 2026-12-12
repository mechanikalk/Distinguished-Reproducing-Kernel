import NativeReplaySeparation

/-! A convergent extraction of a drawing determines its full limit.
If convergence failed at a tolerance, take a rapid sequence alternating
late points from that extraction with late violations of the tolerance. -/
set_option genInjectivity false
set_option maxHeartbeats 1800000
namespace Concise.NativeIncidenceDiagram
variable {X : Type} {Q : X → X → Prop} {e f i x : X} {u : Nat → X}

def Finishes (Q : X → X → Prop) (e f i : X) :=
  ∀ {u}, Drawings Q e f i u → ∃ x, Tends Q e f i u x

theorem RapidTests.lift_subsequence (r : RapidTests Q e f i) (s : Separates Q e f i)
    (h : Drawings Q e f i u) (φ : Nat → Nat) (hφ : ∀ n, n≤φ n)
    (hx : Tends Q e f i (fun n => u (φ n)) x) : Tends Q e f i u x := by
  intro q hq
  apply Classical.byContradiction
  intro hn
  let good m := u m=x ∨ Within Q e f i (u m) x q
  have bad (m : Nat) : ∃ n, m≤n ∧ ¬good n := by
    apply Classical.byContradiction
    intro hc
    exact hn ⟨m,fun n hmn => Classical.byContradiction fun hg => hc ⟨n,hmn,hg⟩⟩
  obtain ⟨N,hN⟩ := h.fast_after
  let a n := n+N n
  let b n := Classical.choose (bad (a n))
  have hb n : a n≤b n ∧ ¬good (b n) := Classical.choose_spec (bad _)
  let ψ n := if n%2=0 then φ (a n) else b n
  have low (n) : a n≤ψ n := by
    unfold ψ
    split
    · exact hφ _
    · exact (hb _).1
  have hr := hN ψ (fun n => Nat.le_trans (Nat.le_add_left _ _) (low n))
  obtain ⟨y,hy⟩ := r.finish hr
  let χ n := a (2*n)
  have χh : ∀ n, n≤χ n := by intro n; unfold χ a; omega
  have even : (fun n => u (ψ (2*n)))=(fun n => u (φ (χ n))) := by
    funext n
    rw [show ψ (2*n)=φ (χ n) by unfold ψ; rw [if_pos (by omega)]; rfl]
  have hy' : DrawsTo Q e f i (fun n => u (ψ n)) y := ⟨hr.drawings,hy⟩
  have he := hy'.skip (fun n => 2*n) (by intro n; dsimp only; omega)
  rw [even] at he
  have eq : y=x := s he (hx.skip χ χh)
  subst y
  obtain ⟨m,hm⟩ := hy q hq
  have hg : good (ψ (2*m+1)) := hm _ (by omega)
  rw [show ψ (2*m+1)=b (2*m+1) by unfold ψ; rw [if_neg (by omega)]] at hg
  exact (hb _).2 hg

theorem RapidTests.finishes (r : RapidTests Q e f i) (s : Separates Q e f i) :
    Finishes Q e f i := by
  intro u h
  obtain ⟨φ,hφ,x,hx⟩ := r.extract h
  exact ⟨x,r.lift_subsequence s h φ hφ hx.2⟩

#print axioms Finishes
#print axioms RapidTests.lift_subsequence
#print axioms RapidTests.finishes
end Concise.NativeIncidenceDiagram
