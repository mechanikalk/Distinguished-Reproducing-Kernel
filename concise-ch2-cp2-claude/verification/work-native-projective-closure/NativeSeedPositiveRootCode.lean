import NativeSeedPositiveRootNat

/-! Cross-multiply the rational interval estimates and read them inside
the integer term tests that define rapid streams. -/
set_option genInjectivity false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
namespace Root

variable {X : Type} {Q : X → X → Prop} {e f i : X}

theorem shifted_square (b d : Nat) :
    (b+d)*(b+d)+b*b = d*d + ((b+d)*b+b*(b+d)) := by
  rw [Nat.mul_add (b+d),distribute b d d,Nat.add_assoc,
    Nat.mul_add b b d,Nat.add_comm (b*d),Nat.add_assoc (d*d),
    Nat.add_comm (b*d),Nat.add_left_comm]

theorem one_way {a b q n : Nat} (le : b ≤ a)
    (near : a*n.succ < q+b*n.succ) :
    (a*a+b*b)*n.succ < q*q+(a*b+b*a)*n.succ := by
  obtain ⟨d,rfl⟩ := gap le
  rw [distribute,Nat.add_comm] at near
  have g := Nat.lt_of_add_lt_add_right near
  have dsmall := Nat.lt_of_le_of_lt (Nat.le_add_left d (d*n)) g
  have qpos := Nat.lt_of_le_of_lt (Nat.zero_le d) dsmall
  rw [shifted_square,distribute,associate d]
  exact Nat.add_lt_add_right (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left d (Nat.le_of_lt g))
    (Nat.mul_lt_mul_of_pos_right dsmall qpos)) _

theorem two_way {a b q n : Nat}
    (ab : a*n.succ < q+b*n.succ) (ba : b*n.succ < q+a*n.succ) :
    (a*a+b*b)*n.succ < q*q+(a*b+b*a)*n.succ := by
  rcases Nat.le_total b a with g|g
  · exact one_way g ab
  · rw [Nat.add_comm (a*a),Nat.add_comm (a*b)]
    exact one_way g ba

def realCode (u d : Nat) : GaussianCode := ⟨.ofNat u,.ofNat 0,d.pred⟩

theorem read_den {d : Nat} (u : Nat) (nonzero : 0 < d) :
    integer_pair (.denominator (realCode u d)) = (d,0) := by
  cases d with
  | zero => exact False.elim (Nat.lt_irrefl _ nonzero)
  | succ n => rfl

theorem read_product {s t : IntegerTerm} {u v : Nat}
    (hs : integer_pair s=(u,0)) (ht : integer_pair t=(v,0)) :
    integer_pair (.mul s t)=(u*v,0) := by
  change ((integer_pair s).1*(integer_pair t).1+(integer_pair s).2*(integer_pair t).2,
    (integer_pair s).1*(integer_pair t).2+(integer_pair s).2*(integer_pair t).1) = _
  rw [hs, ht]
  change (u*v,0+0*v) = _
  rw [Nat.zero_mul]

theorem read_square {s : IntegerTerm} {u v : Nat}
    (hs : integer_pair s=(u,v)) :
    integer_pair (.mul s s)=(u*u+v*v,u*v+v*u) := by
  change ((integer_pair s).1*(integer_pair s).1+(integer_pair s).2*(integer_pair s).2,
    (integer_pair s).1*(integer_pair s).2+(integer_pair s).2*(integer_pair s).1) = _
  rw [hs]

theorem read_diff {s t : IntegerTerm} {u v : Nat}
    (hs : integer_pair s=(u,0)) (ht : integer_pair t=(v,0)) :
    integer_pair (.sub s t)=(u,v) := by
  change ((integer_pair s).1+(integer_pair t).2,(integer_pair s).2+(integer_pair t).1) = _
  rw [hs, ht]
  change (u,0+v) = _
  rw [Nat.zero_add]

theorem read_left {s t : IntegerTerm} {u v : Nat} (n : Nat)
    (hs : integer_pair s=(u,v)) (ht : integer_pair t=(0,0)) :
    integer_pair (.mul (.add s t) (.add (.nat n) .one))=(u*n.succ,v*n.succ) := by
  have sum : integer_pair (.add s t) = (u,v) := by
    change ((integer_pair s).1+(integer_pair t).1,(integer_pair s).2+(integer_pair t).2) = _
    rw [hs,ht]
    rfl
  change ((integer_pair (.add s t)).1*n.succ + (integer_pair (.add s t)).2*0,
     (integer_pair (.add s t)).1*0+(integer_pair (.add s t)).2*n.succ) = _
  rw [sum]
  change (u*n.succ,0+v*n.succ) = _
  rw [Nat.zero_add]

theorem read_less (h : Three Q e f i) {s t : IntegerTerm} {u v q : Nat}
    (hs : integer_pair s=(u,v)) (ht : integer_pair t=(q,0))
    (l : u < q+v) : IntegerTerm.Less Q e f s t := by
  apply (less_pair_iff h s t).mpr
  change (integer_pair t).2+(integer_pair s).1 < (integer_pair t).1+(integer_pair s).2
  rw [hs,ht]
  change 0+u < q+v
  rw [Nat.zero_add]
  exact l

theorem near_real (h : Three Q e f i) {a b d u n : Nat}
    (pd : 0 < d) (pu : 0 < u)
    (ab : a*u*n.succ < d*u + b*d*n.succ)
    (ba : b*d*n.succ < d*u + a*u*n.succ) :
    PointNear Q e f (realCode a d) (realCode b u) n := by
  have dd := read_den a pd
  have du := read_den b pu
  have x := read_diff
    (read_product (s:=.lit (.ofNat a)) (u:=a) rfl du)
    (read_product (s:=.lit (.ofNat b)) (u:=b) rfl dd)
  have y := read_diff
    (read_product (s:=.lit (.ofNat 0)) (u:=0) rfl du)
    (read_product (s:=.lit (.ofNat 0)) (u:=0) rfl dd)
  rw [Nat.zero_mul, Nat.zero_mul] at y
  have q := read_product dd du
  exact read_less h (read_left n (read_square x) (read_square y))
    (read_product q q) (two_way ab ba)

theorem Bracket.close (h : Three Q e f i) {m k l n u v : Nat}
    (a : Bracket m k) (b : Bracket m l)
    (hu : a.lo ≤ u ∧ u ≤ a.hi) (hv : b.lo ≤ v ∧ v ≤ b.hi)
    (hk : n ≤ (k+k).succ) (hl : n ≤ (l+l).succ) :
    PointNear Q e f (realCode u a.den) (realCode v b.den) n := by
  apply near_real h a.positive b.positive (a.near b hu.2 hv.1 hk hl)
  rw [Nat.mul_comm a.den b.den]
  exact b.near a hv.2 hu.1 hl hk

#print axioms Bracket.close
#print axioms shifted_square
#print axioms one_way
#print axioms two_way
#print axioms read_den
#print axioms read_product
#print axioms read_square
#print axioms read_diff
#print axioms read_left
#print axioms read_less
#print axioms near_real
end Root
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
