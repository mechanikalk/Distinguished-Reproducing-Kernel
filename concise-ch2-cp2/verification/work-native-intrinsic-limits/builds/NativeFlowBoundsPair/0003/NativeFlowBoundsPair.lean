import NativeFlowBase

/-! Read a pointwise squared-distance test as a natural inequality.
The two coordinates of a signed pair are its positive and negative contributions. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow
open Seed.Root
variable {X : Type} {Q : X → X → Prop} {e f i : X}
variable {c d : GaussianCode} {n k : Nat}

namespace Bounds

def offset (x y : Int) (a b : Nat) : Nat × Nat :=
  let p := integer_pair (.lit x)
  let q := integer_pair (.lit y)
  (p.1*b+q.2*a, p.2*b+q.1*a)

def direct (p : Nat × Nat) := p.1*p.1+p.2*p.2

def crossed (p : Nat × Nat) := p.1*p.2+p.2*p.1

theorem scale_pair (s t : IntegerTerm) {b : Nat} (ht : integer_pair t=(b,0)) :
    integer_pair (.mul s t) = ((integer_pair s).1*b,(integer_pair s).2*b) := by
  change ((integer_pair s).1*(integer_pair t).1+(integer_pair s).2*(integer_pair t).2,
    (integer_pair s).1*(integer_pair t).2+(integer_pair s).2*(integer_pair t).1) = _
  rw [ht]
  change ((integer_pair s).1*b,0+(integer_pair s).2*b) = _
  rw [Nat.zero_add]

theorem offset_pair (x y : Int) (a b : GaussianCode) :
    integer_pair (.sub (.mul (.lit x) (.denominator b)) (.mul (.lit y) (.denominator a))) =
      offset x y a.den.succ b.den.succ := by
  let s := IntegerTerm.mul (.lit x) (.denominator b)
  let t := IntegerTerm.mul (.lit y) (.denominator a)
  change ((integer_pair s).1+(integer_pair t).2,(integer_pair s).2+(integer_pair t).1) = _
  rw [scale_pair _ _ (b:=b.den.succ) rfl,scale_pair _ _ (b:=a.den.succ) rfl]
  rfl

theorem weighted {s t : IntegerTerm} {p q : Nat × Nat}
    (hs : integer_pair s=p) (ht : integer_pair t=q) (n : Nat) :
    integer_pair (.mul (.add (.mul s s) (.mul t t)) (.add (.nat n) .one)) =
      ((direct p+direct q)*n.succ,(crossed p+crossed q)*n.succ) := by
  rw [scale_pair _ _ (b:=n.succ) rfl]
  have left : integer_pair (.mul s s) = (direct p,crossed p) := read_square hs
  have right : integer_pair (.mul t t) = (direct q,crossed q) := read_square ht
  change (((integer_pair (.mul s s)).1+(integer_pair (.mul t t)).1)*n.succ,
    ((integer_pair (.mul s s)).2+(integer_pair (.mul t t)).2)*n.succ) = _
  rw [left,right]

theorem near_iff (h : Three Q e f i) (c d : GaussianCode) (n : Nat) :
    PointNear Q e f c d n ↔
    let p := offset c.re d.re c.den.succ d.den.succ
    let q := offset c.im d.im c.den.succ d.den.succ
    let t := c.den.succ*d.den.succ
    (direct p+direct q)*n.succ < t*t + (crossed p+crossed q)*n.succ := by
  let s := IntegerTerm.mul (.denominator c) (.denominator d)
  have ds : integer_pair s=(c.den.succ*d.den.succ,0) :=
    read_product (u:=c.den.succ) (v:=d.den.succ) rfl rfl
  have sq := read_product ds ds
  have lhs := weighted (offset_pair c.re d.re c d) (offset_pair c.im d.im c d) n
  unfold PointNear
  dsimp only
  have compare {u : IntegerTerm} {a b : Nat} (left : integer_pair u = (a,b)) :
      (integer_pair (.sub (.mul s s) u)).2 < (integer_pair (.sub (.mul s s) u)).1 ↔
      a < (c.den.succ*d.den.succ)*(c.den.succ*d.den.succ)+b := by
    change (integer_pair (.mul s s)).2+(integer_pair u).1 <
      (integer_pair (.mul s s)).1+(integer_pair u).2 ↔ _
    rw [sq,left]
    change 0+a < _ ↔ _
    rw [Nat.zero_add]
  exact (less_pair_iff h _ _).trans (compare lhs)

theorem reflect (x : Int) :
    integer_pair (.lit (-x)) = ((integer_pair (.lit x)).2,(integer_pair (.lit x)).1) := by
  cases x with
  | negSucc _ => rfl
  | ofNat n => cases n <;> rfl

theorem flip (x y : Int) (a b : Nat) :
    offset (-x) (-y) a b = ((offset x y a b).2,(offset x y a b).1) := by
  unfold offset
  rw [reflect,reflect]

end Bounds

open Bounds

theorem star_near (h : Three Q e f i) (a : PointNear Q e f c d n) :
    PointNear Q e f (starCode c) (starCode d) n := by
  have r := (Bounds.near_iff h _ _ _).mp a
  apply (Bounds.near_iff h _ _ _).mpr
  have pd (z : Nat × Nat) : direct (z.2,z.1) = direct z := Nat.add_comm _ _
  have pc (z : Nat × Nat) : crossed (z.2,z.1) = crossed z := Nat.add_comm _ _
  dsimp only [starCode]
  rw [Bounds.flip,pd,pc]
  exact r

#print axioms Bounds.near_iff
#print axioms star_near
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow
