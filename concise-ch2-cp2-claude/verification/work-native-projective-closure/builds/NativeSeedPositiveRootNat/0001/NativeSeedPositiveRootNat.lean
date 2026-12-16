import NativeFrameSolution

/-! Natural index estimates for the two endpoints of a rational enclosure.
The square-root recursion increments its answer when the next square is met.
All arithmetic identities used in the estimates are constructive. -/
set_option genInjectivity false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
namespace Root

theorem distribute (a b c : Nat) : (a+b)*c = a*c+b*c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

theorem associate (a b c : Nat) : (a*b)*c = a*(b*c) := by
  refine Nat.rec (motive := fun i => (a*b)*i = a*(b*i)) rfl ?_ c
  intro i ih
  rw [Nat.mul_succ, Nat.mul_succ b, Nat.mul_add, ih]

theorem interchange (a b c : Nat) : (a*b)*c = (a*c)*b := by
  rw [associate, Nat.mul_comm b c, associate]

theorem permute (a b c d : Nat) : (a*b)*(c*d) = (a*c)*(b*d) := by
  rw [← associate, interchange a b c, associate (a*c)]

theorem square_le {a b : Nat} (l : a*a ≤ b*b) : a ≤ b := by
  apply Nat.le_of_not_lt
  intro g
  have pa := Nat.lt_of_le_of_lt (Nat.zero_le b) g
  exact Nat.not_le_of_gt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left b (Nat.le_of_lt g))
    (Nat.mul_lt_mul_of_pos_right g pa)) l

theorem gap {a b : Nat} (g : a ≤ b) : ∃ d, b=a+d := by
  refine Nat.le.rec (motive := fun n _ => ∃ d, n=a+d) ⟨0,rfl⟩ ?_ g
  intro n _ ih
  obtain ⟨d,eq⟩ := ih
  exact ⟨d.succ, congrArg Nat.succ eq⟩

def root (n : Nat) : Nat := Nat.rec (motive := fun _ => Nat) 0
  (fun k r => if r.succ*r.succ ≤ k.succ then r.succ else r) n

theorem bounds (n : Nat) : root n * root n ≤ n ∧ n < (root n).succ * (root n).succ := by
  refine Nat.rec (motive := fun m => root m * root m ≤ m ∧ m < (root m).succ * (root m).succ)
    ⟨Nat.le_refl _,Nat.le_refl _⟩ ?_ n
  intro k ih
  have eq : root k.succ =
      (if (root k).succ * (root k).succ ≤ k.succ then (root k).succ else root k) := rfl
  rw [eq]
  by_cases a : (root k).succ * (root k).succ ≤ k.succ
  · rw [if_pos a]
    let u := (root k).succ
    exact ⟨a,Nat.lt_of_le_of_lt ih.2 (Nat.lt_of_le_of_lt
      (Nat.mul_le_mul_right u (Nat.le_succ u))
      (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self u) (Nat.succ_pos _)))⟩
  · rw [if_neg a]
    exact ⟨Nat.le.step ih.1,Nat.lt_of_not_le a⟩

theorem pos {n : Nat} (p : 0 < n) : 0 < root n := by
  have up := (bounds n).2
  cases eq : root n with
  | zero =>
    rw [eq] at up
    exact False.elim (Nat.not_le_of_gt up p)
  | succ m => exact Nat.succ_pos _

theorem width (n : Nat) : n ≤ root n * root n + (root n + root n) := by
  have up := (bounds n).2
  rw [Nat.succ_mul, Nat.mul_succ, Nat.add_succ, Nat.add_assoc] at up
  exact Nat.le_of_succ_le_succ up

/-- Both fractions use the same denominator and their product is exactly
the requested mark. The width estimate is indexed for interleaving. -/
structure Bracket (m k : Nat) where
  lo : Nat
  hi : Nat
  den : Nat
  positive : 0 < den
  ordered : lo ≤ hi
  product : lo*hi = m*(den*den)
  narrow : ∀ n : Nat, n ≤ (k+k).succ →
    hi*(n.succ+n.succ) < den + lo*(n.succ+n.succ)

def bracket (m k : Nat) : Bracket m.succ k :=
  let b := (k+k).succ.succ
  let d := ((b+b)+(b+b)).succ
  let w := m.succ * (d*d)
  let r := root w
  have pr : 0 < r := pos (Nat.mul_pos (Nat.succ_pos _)
    (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))
  { lo := r*r, hi := w, den := r*d
    positive := Nat.mul_pos pr (Nat.succ_pos _)
    ordered := (bounds w).1
    product := by
      change (r*r)*(m.succ * (d*d)) = m.succ*((r*d)*(r*d))
      rw [← associate, Nat.mul_comm (r*r) m.succ, associate, permute r r d d]
    narrow := by
      intro n hn
      let t := n.succ+n.succ
      have small : t ≤ b+b := Nat.add_le_add (Nat.succ_le_succ hn) (Nat.succ_le_succ hn)
      have grow : (r+r)*t < r*d := by
        rw [distribute, ← Nat.mul_add]
        exact Nat.mul_lt_mul_of_pos_left (Nat.succ_le_succ (Nat.add_le_add small small)) pr
      have cap := Nat.mul_le_mul_right t (width w)
      rw [distribute, Nat.add_comm] at cap
      exact Nat.lt_of_le_of_lt cap (Nat.add_lt_add_right grow _) }

namespace Bracket
variable {m i j n u v : Nat}

theorem ordered_cross (a : Bracket m i) (b : Bracket m j) : a.lo*b.den ≤ b.hi*a.den := by
  apply square_le
  rw [permute a.lo b.den a.lo b.den,permute b.hi a.den b.hi a.den]
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ a.ordered))
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ b.ordered))
  rw [a.product, b.product, interchange m (a.den*a.den)]
  exact Nat.le_refl _

theorem widen (a : Bracket m i) (b : Bracket m j) (hn : n ≤ (i+i).succ) :
    a.hi*b.den*(n.succ+n.succ) < a.den*b.den + a.lo*b.den*(n.succ+n.succ) := by
  have cap := Nat.mul_lt_mul_of_pos_right (a.narrow n hn) b.positive
  rw [distribute, interchange a.hi, interchange a.lo] at cap
  exact cap

theorem near (a : Bracket m i) (b : Bracket m j) (hu : u ≤ a.hi) (hv : b.lo ≤ v)
    (hi : n ≤ (i+i).succ) (hj : n ≤ (j+j).succ) :
    u*b.den*n.succ < a.den*b.den + v*a.den*n.succ := by
  let t := n.succ+n.succ
  have ui := Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_right t (Nat.mul_le_mul_right b.den hu)) (a.widen b hi)
  have vj := Nat.lt_of_lt_of_le (b.widen a hj)
    (Nat.add_le_add_left (Nat.mul_le_mul_right t (Nat.mul_le_mul_right a.den hv)) _)
  rw [Nat.mul_comm b.den a.den] at vj
  have middle := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right t (a.ordered_cross b)) vj
  have both := Nat.lt_trans ui (Nat.add_lt_add_left middle _)
  rw [Nat.mul_add, Nat.mul_add (v*a.den), ← Nat.add_assoc, Nat.add_add_add_comm] at both
  exact Nat.lt_of_not_le (fun bad => Nat.not_le_of_gt both (Nat.add_le_add bad bad))

#print axioms ordered_cross
#print axioms widen
#print axioms near
end Bracket

#print axioms bracket
#print axioms distribute
#print axioms associate
#print axioms interchange
#print axioms permute
#print axioms square_le
#print axioms gap
#print axioms bounds
#print axioms pos
#print axioms width
end Root
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
