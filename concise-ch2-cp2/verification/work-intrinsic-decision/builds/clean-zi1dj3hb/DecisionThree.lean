import GapEntry

/- The rational norm obstruction by descent. Use explicit residues to
   keep the proof independent of the natural-number division library. -/
set_option autoImplicit false
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

namespace ThreeDescent

theorem assoc (a b c : Nat) : a*b*c = a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, ih, Nat.mul_succ b c, Nat.mul_add]

theorem residues (a : Nat) : ∃ x, a = 3*x ∨ a = 3*x+1 ∨ a = 3*x+2 := by
  induction a with
  | zero => exact ⟨0,.inl rfl⟩
  | succ a ih =>
    obtain ⟨x,h⟩ := ih
    rcases h with h | h | h
    · exact ⟨x,.inr (.inl (congrArg Nat.succ h))⟩
    · exact ⟨x,.inr (.inr (congrArg Nat.succ h))⟩
    · exact ⟨x.succ,.inl (congrArg Nat.succ h)⟩

theorem square (x r : Nat) :
    (3*x+r)*(3*x+r) = 3*(x*(3*x+r)+x*r)+r*r := by
  rw [Nat.mul_add, Nat.mul_comm (3*x+r) (3*x), Nat.mul_comm (3*x+r) r,
    Nat.mul_add r, Nat.mul_comm r (3*x), ← Nat.add_assoc, assoc 3 x, assoc 3 x,
    ← Nat.mul_add]

theorem split_square (a : Nat) : (∃ x, a = 3*x) ∨ ∃ y, a*a = 3*y+1 := by
  obtain ⟨x,h⟩ := residues a
  rcases h with h | h | h
  · exact .inl ⟨x,h⟩
  · rw [h]
    exact .inr ⟨_,square x 1⟩
  · rw [h]
    exact .inr ⟨(x*(3*x+2)+x*2).succ, square x 2⟩

theorem nonzero_residue (x y r : Nat) (pos : 0 < r) (lt : r < 3) :
    3*x+r ≠ 3*y := by
  cases Nat.lt_or_ge x y with
  | inl h =>
    exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left lt (3*x))
      (Nat.mul_le_mul_left 3 h))
  | inr h =>
    exact fun eq => Nat.ne_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 3 h)
      (Nat.lt_add_of_pos_right pos)) eq.symm

theorem factor {a b c : Nat} (eq : a*a+b*b = 3*c) : ∃ x, a = 3*x := by
  rcases split_square a with h | ⟨x,h⟩
  · exact h
  rw [h] at eq
  rcases split_square b with ⟨y,k⟩ | ⟨y,k⟩
  · rw [k, Nat.add_right_comm, assoc 3 y, ← Nat.mul_add] at eq
    exact False.elim (nonzero_residue _ _ 1 (by decide) (by decide) eq)
  · rw [k, ← Nat.add_assoc, Nat.add_right_comm (3*x) 1, ← Nat.mul_add] at eq
    exact False.elim (nonzero_residue _ _ 2 (by decide) (by decide) eq)

theorem triple_square (x : Nat) : 3*x*(3*x) = 3*(3*(x*x)) := by
  rw [assoc 3 x, Nat.mul_comm x (3*x), assoc 3 x]

#print axioms assoc
#print axioms residues
#print axioms square
#print axioms split_square
#print axioms nonzero_residue
#print axioms factor
#print axioms triple_square
end ThreeDescent

theorem no_norm_three (a b d : Nat) (pos : 0 < d) (eq : a*a+b*b=3*(d*d)) : False := by
  induction d using Nat.strongRecOn generalizing a b with
  | ind d ih =>
    obtain ⟨x,hx⟩ := ThreeDescent.factor eq
    obtain ⟨y,hy⟩ := ThreeDescent.factor ((Nat.add_comm _ _).trans eq)
    rw [hx, hy, ThreeDescent.triple_square, ThreeDescent.triple_square, ← Nat.mul_add, ← Nat.mul_add] at eq
    have sq := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) eq
    have dz : d*d + 0*0 = 3*(x*x+y*y) := sq.symm
    obtain ⟨z,hz⟩ := ThreeDescent.factor dz
    rw [hz] at pos sq
    have zp : 0 < z := by
      cases z with
      | zero => exact False.elim (Nat.not_lt_zero 0 pos)
      | succ n => exact Nat.succ_pos n
    have zd : z < d := by
      have step := Nat.mul_lt_mul_of_pos_right (by decide : 1 < 3) zp
      rw [Nat.one_mul, ← hz] at step
      exact step
    rw [ThreeDescent.triple_square] at sq
    exact ih z zd x y zp (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) sq)

#print axioms no_norm_three

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
