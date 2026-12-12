import PairingBounds
import ConstructiveLog2
namespace Concise.RoundtripReductionDraft

theorem sqrt_upper (n : Nat) : n<(Nat.sqrt n+1)*(Nat.sqrt n+1) :=
  sqrt_upper_of_initial n (initial_sqrt_guess_upper n)

theorem sqrt_unique (n q : Nat) (hlo : q*q≤n) (hhi : n<(q+1)*(q+1)) : Nat.sqrt n=q :=
  sqrt_unique_of_upper n q (sqrt_upper n) hlo hhi

theorem sqrt_square_band (q a : Nat) (ha : a≤q+q) : Nat.sqrt (q*q+a)=q := by
  apply sqrt_unique
  · exact Nat.le_add_right _ _
  · rw [square_add_one]
    exact Nat.add_lt_add_left (Nat.lt_succ_of_le ha) _

theorem sub_added_left (a b : Nat) : a+b-a=b :=
  (congrArg (fun x => x-a) (Nat.add_comm a b)).trans (sub_added_right b a)

theorem unpair_pair (a b : Nat) : Nat.unpair (Nat.pair a b)=(a,b) := by
  delta Nat.pair
  by_cases h : a<b
  · rw [if_pos h]
    have hs := sqrt_square_band b a (Nat.le_trans (Nat.le_of_lt h) (Nat.le_add_right b b))
    delta Nat.unpair
    rw [hs]
    dsimp only
    rw [sub_added_left, if_pos h]
  · rw [if_neg h]
    have hs : Nat.sqrt (a*a+a+b)=a := by
      rw [Nat.add_assoc]
      exact sqrt_square_band a (a+b) (Nat.add_le_add_left (Nat.le_of_not_gt h) a)
    delta Nat.unpair
    rw [hs]
    dsimp only
    rw [Nat.add_assoc, sub_added_left,
      if_neg (Nat.not_lt_of_ge (Nat.le_add_right a b)), sub_added_left]

end Concise.RoundtripReductionDraft
#print axioms Concise.RoundtripReductionDraft.sqrt_upper
#print axioms Concise.RoundtripReductionDraft.sqrt_unique
#print axioms Concise.RoundtripReductionDraft.sqrt_square_band
#print axioms Concise.RoundtripReductionDraft.sub_added_left
#print axioms Concise.RoundtripReductionDraft.unpair_pair
