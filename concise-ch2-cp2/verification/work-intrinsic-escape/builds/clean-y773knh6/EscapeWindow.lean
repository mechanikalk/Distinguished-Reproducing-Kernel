import EscapeSquares

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.FieldModel
open ClaudeModel ClaudeModel.Fld
open NativeIncidencePlane (Origin Radial Plus Times Inverse Opposite)
open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidenceDiagram.LocalBook.Profile.Continuity
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Fibres
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
namespace Escape

/- A rational witness of the closed unit interval. -/
def Interval (x : Ground) :=
  ∃ a b : Nat, 0<b ∧ a≤b ∧ num b * x = num a

theorem interval_zero : Interval 𝟘 :=
  ⟨0,1,Nat.succ_pos _,Nat.zero_le _,mul_zero _⟩

theorem interval_sq {x : Ground} (w : Interval x) : IsSquare x := by
  obtain ⟨_,_,p,_,h⟩ := w
  exact nat_ratio p h

theorem interval_complement {x : Ground} (w : Interval x) : IsSquare (𝟙 + -x) := by
  obtain ⟨a,b,p,le,h⟩ := w
  apply nat_ratio (a:=b-a) p
  apply add_cancel (a:=num a)
  rw [← cast_add,Rational.N.add_sub_of_le le,mulD,mul1,mul_neg,h]
  fring

theorem interval_step {x y : Ground} {d : Nat} (w : Interval x) (small : d ≤ 3)
    (g : num 4*y = num d + x) : Interval y := by
  obtain ⟨a,b,p,le,h⟩ := w
  have bd := Nat.add_le_add (Nat.mul_le_mul_left b small) le
  refine ⟨b*d+a,b*4,Nat.mul_pos p (Nat.succ_pos _),bd,?_⟩
  rw [cast_mul,mulA,g,mulD,h,cast_add,cast_mul]

theorem interval_distance {x y : Ground} (u : Interval x) (v : Interval y) :
    ∃ a b : Nat, 0<b ∧ a≤b ∧
      (num b * (x + -y) = num a ∨ num b * (y + -x) = num a) := by
  obtain ⟨a,b,p,le,h⟩ := u
  obtain ⟨c,d,q,lt,k⟩ := v
  have s : num (b*d)*x = num (a*d) := by
    rw [cast_mul,cast_mul,← h,mulA,mulA,mulC (num d) x]
  have t : num (b*d)*y = num (b*c) := by rw [cast_mul,cast_mul,mulA,k]
  have split {r s : Nat} {z w : Ground}
      (hz : num (b*d)*z = num r) (hw : num (b*d)*w = num s) (l : s≤r) :
      num (b*d) * (z + -w) = num (r-s) := by
    apply add_cancel (a:=num s)
    rw [← cast_add,Rational.N.add_sub_of_le l,mulD,mul_neg,hz,hw]
    fring
  rcases Nat.le_total (a*d) (b*c) with l|l
  · exact ⟨b*c-a*d,_,Nat.mul_pos p q,Nat.le_trans (Nat.sub_le _ _) (Nat.mul_le_mul_left b lt),
      .inr (split t s l)⟩
  exact ⟨a*d-b*c,_,Nat.mul_pos p q,Nat.le_trans (Nat.sub_le _ _) (Nat.mul_le_mul_right d le),
    .inl (split s t l)⟩

#print axioms Interval
#print axioms interval_zero
#print axioms interval_sq
#print axioms interval_complement
#print axioms interval_step
#print axioms interval_distance
end Escape
end Concise.FieldModel
