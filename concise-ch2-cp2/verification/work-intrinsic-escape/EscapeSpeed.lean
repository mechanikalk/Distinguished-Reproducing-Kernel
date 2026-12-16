import EscapeNested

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

theorem speed_arithmetic {d n a b : Nat} {x : Ground}
    (lim : n+1 < d) (pos : 0<b) (le : a≤b)
    (h : num (b*d) * x = num a) :
    ∃ i j : Nat, 0<i ∧ 0<j ∧ num j * (x*x*num (n+1)) + num i = num j := by
  have dp : 0<d := Nat.lt_trans (Nat.succ_pos _) lim
  have bd := Nat.mul_pos pos dp
  have sq : a*a ≤ b*b := Nat.le_trans (Nat.mul_le_mul_right a le) (Nat.mul_le_mul_left b le)
  have u : d ≤ d*d := by
    have l := Nat.mul_le_mul_left d (show 1 ≤ d from dp)
    rw [Nat.mul_one] at l
    exact l
  have bound : a*a*(n+1) < (b*d)*(b*d) := by
    have lt := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_lt_of_le lim u) (Nat.mul_pos pos pos)
    have goal := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (n+1) sq) lt
    rw [← Rational.N.mul_assoc (b*b) d d, Rational.N.mul_right_comm b b d,
      Rational.N.mul_assoc (b*d) b d] at goal
    exact goal
  refine ⟨_,_,Rational.N.sub_pos_of_lt bound,Nat.mul_pos bd bd,?_⟩
  have a' : num ((b*d)*(b*d)) * (x*x*num (n+1)) = num (a*a*(n+1)) := by
    rw [cast_mul (b*d),cast_mul (a*a),cast_mul a,← h]
    fring
  rw [a',← cast_add,Rational.N.add_sub_of_le (Nat.le_of_lt bound)]

theorem sample_speed (pick : Nat → Nat → Nat) (cap : ∀ n a, pick n a ≤ 3)
    (n r s : Nat) (nr : n ≤ r) (ns : n ≤ s) : ∃ i j : Nat, 0<i ∧ 0<j ∧
    num j * ((sample pick r + -sample pick s)*(sample pick r + -sample pick s)*num (n+1)) +
      num i = num j := by
  obtain ⟨a,b,p,le,g⟩ := interval_distance (nested pick cap nr) (nested pick cap ns)
  have diff (x y : Ground) :
      num (b*den n)*(x + -y) = num b * (offset pick n x + -offset pick n y) := by
    unfold offset
    rw [cast_mul]
    fring
  rcases g with h|h
  · exact speed_arithmetic (den_big n) p le ((diff _ _).trans h)
  rw [show (sample pick r + -sample pick s)*(sample pick r + -sample pick s) =
      (sample pick s + -sample pick r)*(sample pick s + -sample pick r) by fring]
  exact speed_arithmetic (den_big n) p le ((diff _ _).trans h)

#print axioms speed_arithmetic
#print axioms sample_speed
end Escape
end Concise.FieldModel
