import ReturnCubicGapRecord

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 750000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.FieldModel Concise.FieldModel.Base Concise.FieldModel.Rational

/- Integer arithmetic in the existing rational field, using signed
   pairs only as witnesses. No canonical reduction of a fraction is needed. -/
def cu_nat (n : Nat) : Rational.Q := frac n 0 1 Nat.zero_lt_one

theorem cu_nat_zero : cu_nat 0 = Base.zero := rfl

theorem cu_nat_add (a b : Nat) : cu_nat (a+b) = cu_nat a + cu_nat b := by
  change _ = plus _ _
  unfold cu_nat frac
  rw [plus_pack]
  apply congrArg pack
  refine Raw.ext ?_ rfl
  apply Diff.ext
  · change a+b = a*1+b*1
    rw [Nat.mul_one, Nat.mul_one]
  · rfl

theorem cu_nat_mul (a b : Nat) : cu_nat (a*b) = cu_nat a * cu_nat b :=
  (cb_times a 1 b 0 1 Nat.zero_lt_one Nat.zero_lt_one).symm

theorem cu_nat_nz {n : Nat} (hn : 0 < n) : cu_nat n ≠ Base.zero := by
  intro h
  have bad := (Square.cross (a := n) (n := 0) (hb := Nat.zero_lt_one)
    (hd := Nat.zero_lt_one)).mp h
  rw [Nat.mul_one] at bad
  exact Nat.ne_of_gt hn bad

theorem cu_sub_fraction (a b : Nat) :
    cu_nat a + -cu_nat b = frac a b 1 Nat.zero_lt_one := by
  change plus _ (Rational.neg _) = _
  unfold cu_nat frac
  rw [neg_pack,plus_pack]
  apply congrArg pack
  refine Raw.ext ?_ rfl
  apply Diff.ext
  · change a*1 + 0*1 = a
    rw [Nat.mul_one,Nat.zero_mul,Nat.add_zero]
  · change 0*1+b*1 = b
    rw [Nat.mul_one b,Nat.zero_mul,Nat.zero_add]

def cu_int (z : Rational.Q) : Prop := ∃ a b : Nat, z = cu_nat a + -cu_nat b

theorem cu_int_nat (a : Nat) : cu_int (cu_nat a) :=
  ⟨a,0,by rw [cu_nat_zero,neg_zero,add0]⟩

theorem cu_int_neg {x : Rational.Q} (h : cu_int x) : cu_int (-x) := by
  obtain ⟨a,b,e⟩ := h
  exact ⟨b,a,by rw [e]; bring_nf⟩

theorem cu_int_add {x y : Rational.Q} (h : cu_int x) (g : cu_int y) : cu_int (x+y) := by
  obtain ⟨a,b,e⟩ := h
  obtain ⟨c,d,f⟩ := g
  exact ⟨a+c,b+d,by rw [e,f,cu_nat_add,cu_nat_add]; bring_nf⟩

theorem cu_int_mul {x y : Rational.Q} (h : cu_int x) (g : cu_int y) : cu_int (x*y) := by
  obtain ⟨a,b,e⟩ := h
  obtain ⟨c,d,f⟩ := g
  refine ⟨a*c+b*d,a*d+b*c,?_⟩
  rw [e,f,cu_nat_add,cu_nat_add,cu_nat_mul,cu_nat_mul,cu_nat_mul,cu_nat_mul]
  bring_nf

theorem cu_sign {x : Rational.Q} (h : cu_int x) :
    ∃ k : Nat, x = cu_nat k ∨ x = -cu_nat k := by
  obtain ⟨a,b,e⟩ := h
  rcases Nat.le_total a b with le|le
  · refine ⟨b-a,Or.inr ?_⟩
    have u : cu_nat a + cu_nat (b-a) = cu_nat b := by
      rw [← cu_nat_add,N.add_sub_of_le le]
    rw [e,← u]
    bring_nf
  refine ⟨a-b,Or.inl ?_⟩
  have u : cu_nat b + cu_nat (a-b) = cu_nat a := by
    rw [← cu_nat_add,N.add_sub_of_le le]
  rw [e,← u]
  bring_nf

def cu_den (x : Rational.Q) : Nat := (unpack x).den

theorem cu_den_pos (x : Rational.Q) : 0 < cu_den x := (unpack x).pos

theorem cu_clear (x : Rational.Q) : cu_int (cu_nat (cu_den x)*x) := by
  refine ⟨(unpack x).num.a,(unpack x).num.b,?_⟩
  rw [cu_sub_fraction]
  have repr : frac (unpack x).num.a (unpack x).num.b (cu_den x) (cu_den_pos x) = x :=
    pack_unpack x
  apply Eq.trans (congrArg (fun y => cu_nat (cu_den x)*y) repr.symm)
  dsimp only [cu_nat]
  rw [cb_times]
  apply (frac_eq _ _ _ _ _ _ _ _).mpr
  rw [Nat.mul_one,Nat.mul_one,Nat.one_mul,Nat.mul_comm (cu_den x),
    Nat.mul_comm (cu_den x),Nat.add_comm]

/-- Euclidean division with a positive modulus, using only induction. -/
theorem cu_division (a n : Nat) (hn : 0 < n) : ∃ q r : Nat, r < n ∧ a = n*q + r := by
  induction a with
  | zero => exact ⟨0,0,hn,rfl⟩
  | succ a ih =>
    obtain ⟨q,r,l,e⟩ := ih
    cases Nat.decEq r.succ n with
    | isTrue eq =>
      refine ⟨q+1,0,hn,?_⟩
      rw [Nat.mul_succ,Nat.add_zero,e]
      exact (Nat.add_succ _ _).symm.trans (congrArg (fun u => n*q+u) eq)
    | isFalse ne =>
      exact ⟨q,r.succ,Nat.lt_of_le_of_ne l ne,by rw [e]; exact (Nat.add_succ _ _).symm⟩

/-- Every signed difference also has a nonnegative remainder. -/
theorem cu_remainder (x : Rational.Q) (h : cu_int x) (n : Nat) (hn : 0 < n) :
    ∃ k : Rational.Q, ∃ r : Nat, cu_int k ∧ r < n ∧ x = cu_nat n*k + cu_nat r := by
  obtain ⟨a,b,e⟩ := h
  cases n with
  | zero => exact (Nat.lt_irrefl 0 hn).elim
  | succ n =>
    obtain ⟨q,r,l,u⟩ := cu_division (a+n*b) n.succ hn
    have eq := congrArg cu_nat u
    rw [cu_nat_add,cu_nat_add,cu_nat_mul,cu_nat_mul] at eq
    refine ⟨cu_nat q + -cu_nat b,r,⟨q,b,rfl⟩,l,?_⟩
    have ns : cu_nat n.succ = cu_nat n + Base.one := cu_nat_add n 1
    rw [ns] at eq ⊢
    rw [e]
    calc
      _ = cu_nat a + cu_nat n*cu_nat b + -((cu_nat n + Base.one)*cu_nat b) := by bring_nf
      _ = _ := by rw [eq]; bring_nf

#print axioms cu_nat
#print axioms cu_nat_zero
#print axioms cu_nat_add
#print axioms cu_nat_mul
#print axioms cu_nat_nz
#print axioms cu_sub_fraction
#print axioms cu_int
#print axioms cu_int_nat
#print axioms cu_int_neg
#print axioms cu_int_add
#print axioms cu_int_mul
#print axioms cu_sign
#print axioms cu_den
#print axioms cu_den_pos
#print axioms cu_clear
#print axioms cu_division
#print axioms cu_remainder
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
