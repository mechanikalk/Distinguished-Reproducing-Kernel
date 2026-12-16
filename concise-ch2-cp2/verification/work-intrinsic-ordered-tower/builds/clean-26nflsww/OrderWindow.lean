import OrderFloor
import FiniteEntry

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 4500000
set_option maxRecDepth 16000
namespace Concise.FieldModel.Mesh
open ClaudeModel ClaudeModel.Fld
variable {F : Type} [Fld F]

/- A rational witness of the closed unit interval. -/
def Interval (x : F) :=
  ∃ a b : Nat, 0<b ∧ a≤b ∧ count F b * x = count F a

theorem interval_zero : Interval (𝟘 : F) :=
  ⟨0,1,Nat.succ_pos _,Nat.zero_le _,mul_zero _⟩

theorem interval_step {x y : F} {d : Nat} (w : Interval x) (small : d ≤ 3)
    (g : count F 4*y = count F d + x) : Interval y := by
  obtain ⟨a,b,p,le,h⟩ := w
  have bd := Nat.add_le_add (Nat.mul_le_mul_left b small) le
  refine ⟨b*d+a,b*4,Nat.mul_pos p (Nat.succ_pos _),bd,?_⟩
  rw [count_mul,mulA,g,mulD,h,count_add,count_mul]

theorem interval_distance {x y : F} (u : Interval x) (v : Interval y) :
    ∃ a b : Nat, 0<b ∧ a≤b ∧
      (count F b * (x + -y) = count F a ∨ count F b * (y + -x) = count F a) := by
  obtain ⟨a,b,p,le,h⟩ := u
  obtain ⟨c,d,q,lt,k⟩ := v
  have s : count F (b*d)*x = count F (a*d) := by
    rw [count_mul,count_mul,← h,mulA,mulA,mulC (count F d) x]
  have t : count F (b*d)*y = count F (b*c) := by rw [count_mul,count_mul,mulA,k]
  have split {r s : Nat} {z w : F}
      (hz : count F (b*d)*z = count F r) (hw : count F (b*d)*w = count F s) (l : s≤r) :
      count F (b*d) * (z + -w) = count F (r-s) := by
    apply add_cancel (a:=count F s)
    rw [← count_add,Rational.N.add_sub_of_le l,mulD,mul_neg,hz,hw]
    fring
  rcases Nat.le_total (a*d) (b*c) with l|l
  · exact ⟨b*c-a*d,_,Nat.mul_pos p q,Nat.le_trans (Nat.sub_le _ _) (Nat.mul_le_mul_left b lt),
      .inr (split t s l)⟩
  exact ⟨a*d-b*c,_,Nat.mul_pos p q,Nat.le_trans (Nat.sub_le _ _) (Nat.mul_le_mul_right d le),
    .inl (split s t l)⟩


#print axioms interval_zero
#print axioms interval_step
#print axioms interval_distance
end Concise.FieldModel.Mesh
