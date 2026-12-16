import NativeFlowBase

/-! Moving intervals for rational targets a/d at least one.
The endpoints have the same positive denominator and their product
is the target. Bounds use only natural numbers and cross products. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow
open Seed
open Seed.Root (distribute associate interchange permute)

namespace Moving

def rate (n : Nat) := n.succ+n.succ+n.succ

theorem rate_le {n k : Nat} (g : n ≤ k) : rate n ≤ rate k :=
  Nat.add_le_add (Nat.add_le_add (Nat.succ_le_succ g) (Nat.succ_le_succ g)) (Nat.succ_le_succ g)

theorem rate_pos (n : Nat) : 0 < rate n :=
  Nat.lt_of_lt_of_le (Nat.succ_pos _) (Nat.le_add_left _ _)

structure Interval (a d k : Nat) where
  lo : Nat
  hi : Nat
  den : Nat
  positive : 0 < den
  ordered : lo ≤ hi
  product : lo*hi*d = a*(den*den)
  narrow : ∀ n, n ≤ (k+k).succ → hi*rate n < den + lo*rate n

variable {a b d f k j n u v : Nat}

def interval (a d k : Nat) (pd : 0 < d) (ge : d ≤ a) : Interval a d k :=
  let t := rate (k+k).succ
  let l := (t+t).succ
  let w := (a*d)*(l*l)
  let r := Root.root w
  have pr : 0 < r := Root.pos (Nat.mul_pos (Nat.mul_pos (Nat.lt_of_lt_of_le pd ge) pd)
    (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))
  { lo := r*r, hi := w, den := r*(d*l)
    positive := Nat.mul_pos pr (Nat.mul_pos pd (Nat.succ_pos _))
    ordered := (Root.bounds w).1
    product := by
      have eq : w*d = a*((d*l)*(d*l)) := by
        change ((a*d)*(l*l))*d = _
        rw [interchange (a*d),associate a d d,associate,permute d d l l]
      rw [associate (r*r), eq, ← associate, Nat.mul_comm (r*r) a,
        associate, permute r r (d*l) (d*l)]
    narrow := by
      intro n hn
      have small : rate n ≤ t := rate_le hn
      have grow : (r+r)*rate n < r*(d*l) := by
        rw [distribute, ← Nat.mul_add]
        exact Nat.mul_lt_mul_of_pos_left (Nat.lt_of_lt_of_le
          (show rate n+rate n < l from Nat.succ_le_succ (Nat.add_le_add small small))
          (Nat.le_mul_of_pos_left _ pd)) pr
      have cap := Nat.mul_le_mul_right (rate n) (Root.width w)
      rw [distribute, Nat.add_comm] at cap
      exact Nat.lt_of_le_of_lt cap (Nat.add_lt_add_right grow _) }

namespace Interval

theorem upper (x : Interval a d k) (pd : 0 < d) (ge : d ≤ a) : x.den ≤ x.hi := by
  apply Root.square_le
  apply Nat.le_of_mul_le_mul_right _ pd
  rw [Nat.mul_comm (x.den*x.den)]
  apply Nat.le_trans (Nat.mul_le_mul_right _ ge)
  rw [← x.product]
  exact Nat.mul_le_mul_right d (Nat.mul_le_mul_right _ x.ordered)

theorem cross (x : Interval a d k) (y : Interval b f j) :
    (x.lo*y.den)*(x.hi*y.den)*d = a*((x.den*y.den)*(x.den*y.den)) := by
  rw [permute,interchange (x.lo*x.hi),x.product,associate,permute x.den x.den y.den y.den]

private theorem rescale {p q s : Nat} (prod : p*q*d = a*(s*s)) (f t : Nat) :
    (p*t*q)*(d*f) = (a*f*t)*(s*s) := by
  rw [interchange p t q,← associate,interchange (p*q) t d,prod,
    interchange a (s*s) t,interchange (a*t) (s*s) f,interchange a t f]

/-- If the lower endpoint of x were too far above the upper endpoint
of y, multiplying the gap by the upper endpoint of x would witness at
least as large a gap between the targets. -/
theorem middle (x : Interval a d k) (y : Interval b f j) (pd : 0 < d) (ge : d ≤ a)
    (cl : Close a d b f (rate n)) :
    x.lo*y.den*rate n < x.den*y.den + y.hi*x.den*rate n := by
  let s := x.den*y.den
  let t := rate n
  have ps : 0 < s := Nat.mul_pos x.positive y.positive
  apply Nat.lt_of_not_le
  intro bad
  have cmp : y.hi*x.den ≤ x.lo*y.den :=
    Nat.le_of_mul_le_mul_right (Nat.le_trans (Nat.le_add_left _ _) bad) (rate_pos n)
  have lower := Nat.le_trans (Nat.mul_le_mul_right x.den y.ordered)
    (Nat.le_trans cmp (Nat.mul_le_mul_right y.den x.ordered))
  have upper := Nat.mul_le_mul_right y.den (x.upper pd ge)
  have bound := Nat.mul_le_mul_right (x.hi*y.den) bad
  rw [distribute] at bound
  have I := Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left s upper)
    (Nat.mul_le_mul_left _ lower)) bound
  have L := Nat.mul_le_mul_right (d*f) I
  have p := rescale (x.cross y) f t
  have yprod := y.cross x
  rw [Nat.mul_comm (y.lo*x.den),Nat.mul_comm y.den x.den] at yprod
  have q := rescale yprod d t
  rw [Nat.mul_comm f d] at q
  rw [distribute,Nat.mul_comm (s*s),p,q,← distribute] at L
  exact Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_right cl (Nat.mul_pos ps ps)) L

theorem widen (x : Interval a d k) (y : Interval b f j) (hn : n ≤ (k+k).succ) :
    x.hi*y.den*rate n < x.den*y.den + x.lo*y.den*rate n := by
  have cap := Nat.mul_lt_mul_of_pos_right (x.narrow n hn) y.positive
  rw [distribute,interchange x.hi,interchange x.lo] at cap
  exact cap

private theorem thirds {a b s n : Nat}
    (g : a*rate n < s+(s+(s+b*rate n))) : a*n.succ < s+b*n.succ := by
  apply Nat.lt_of_not_le
  intro bad
  have all := Nat.add_le_add (Nat.add_le_add bad bad) bad
  rw [Nat.add_add_add_comm s (b*n.succ) s (b*n.succ),
    Nat.add_add_add_comm (s+s),Nat.add_assoc (s+s),Nat.add_assoc s s] at all
  unfold rate at g
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_add b,Nat.mul_add b] at g
  exact Nat.not_le_of_gt g all

theorem near (x : Interval a d k) (y : Interval b f j) (pd : 0 < d) (ge : d ≤ a)
    (cl : Close a d b f (rate n)) (hu : u ≤ x.hi) (hv : y.lo ≤ v)
    (hi : n ≤ (k+k).succ) (hj : n ≤ (j+j).succ) :
    u*y.den*n.succ < x.den*y.den + v*x.den*n.succ := by
  have left := Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hu)) (x.widen y hi)
  have right := Nat.lt_of_lt_of_le (y.widen x hj)
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hv)) _)
  rw [Nat.mul_comm y.den x.den] at right
  have mid := Nat.lt_trans (x.middle y pd ge cl) (Nat.add_lt_add_left right _)
  exact thirds (Nat.lt_trans left (Nat.add_lt_add_left mid _))

#print axioms upper
#print axioms cross
#print axioms middle
#print axioms widen
#print axioms near
end Interval

#print axioms rate_le
#print axioms rate_pos
#print axioms interval
end Moving
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow
