import PositiveEntry

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptSign
open Seed
open Seed.Root (distribute associate interchange permute)
open Flow.Moving (Interval rate rate_le)

theorem script_sign_zero (n : Nat) : 0*rate n < 1 + 0*rate n := by
  rw [Nat.zero_mul]
  exact Nat.succ_pos _

theorem script_sign_radical_pos (b d n : Nat) (pd : 0 < d) :
    0 < Root.root ((b.succ*d)*(n.succ*n.succ)) :=
  Root.pos (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) pd)
    (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))

theorem script_sign_den_pos (r d n : Nat) (pr : 0 < r) (pd : 0 < d) :
    0 < r*(d*n.succ) :=
  Nat.mul_pos pr (Nat.mul_pos pd (Nat.succ_pos _))

theorem script_sign_ordered (w : Nat) : Root.root w * Root.root w ≤ w :=
  (Root.bounds w).1

theorem script_sign_product (a d l r : Nat) :
    (r*r)*((a*d)*(l*l))*d = a*((r*(d*l))*(r*(d*l))) := by
  have eq : ((a*d)*(l*l))*d = a*((d*l)*(d*l)) := by
    rw [interchange (a*d),associate a d d,associate,permute d d l l]
  rw [associate (r*r), eq, ← associate, Nat.mul_comm (r*r) a,
    associate, permute r r (d*l) (d*l)]

theorem script_sign_narrow (k d w : Nat) (pd : 0 < d) (pr : 0 < Root.root w) :
    let t := rate (k+k).succ
    let l := (t+t).succ
    let r := Root.root w
    ∀ n, n ≤ (k+k).succ → w*rate n < r*(d*l) + r*r*rate n := by
  intro t l r n hn
  have small : rate n ≤ t := rate_le hn
  have grow : (r+r)*rate n < r*(d*l) := by
    rw [distribute, ← Nat.mul_add]
    exact Nat.mul_lt_mul_of_pos_left (Nat.lt_of_lt_of_le
      (show rate n+rate n < l from Nat.succ_le_succ (Nat.add_le_add small small))
      (Nat.le_mul_of_pos_left _ pd)) pr
  have cap := Nat.mul_le_mul_right (rate n) (Root.width w)
  rw [distribute, Nat.add_comm] at cap
  exact Nat.lt_of_le_of_lt cap (Nat.add_lt_add_right grow _)

/-- Intervals for every nonnegative rational target, including zero.
    For a positive numerator the integer square root only needs
    positivity of the radicand. -/
def script_sign_interval (a d k : Nat) (pd : 0 < d) : Flow.Moving.Interval a d k :=
  Nat.casesOn (motive := fun b => Interval b d k) a
    { lo := 0, hi := 0, den := 1
      positive := Nat.succ_pos Nat.zero
      ordered := Nat.le_refl Nat.zero
      product := Nat.zero_mul d
      narrow := fun n _ => script_sign_zero n }
    (fun b =>
      let t := rate (k+k).succ
      let n := t+t
      let l := n.succ
      let u := b.succ
      let w := (u*d)*(l*l)
      let r := Root.root w
      have pr := script_sign_radical_pos b d n pd
      { lo := r*r, hi := w, den := r*(d*l)
        positive := script_sign_den_pos r d n pr pd
        ordered := script_sign_ordered w
        product := script_sign_product u d l r
        narrow := script_sign_narrow k d w pd pr })

#print axioms script_sign_zero
#print axioms script_sign_radical_pos
#print axioms script_sign_den_pos
#print axioms script_sign_ordered
#print axioms script_sign_product
#print axioms script_sign_narrow
#print axioms script_sign_interval
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptSign
