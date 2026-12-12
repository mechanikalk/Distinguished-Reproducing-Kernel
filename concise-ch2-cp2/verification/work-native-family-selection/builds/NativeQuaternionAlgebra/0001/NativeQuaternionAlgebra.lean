import NativeJointObservation

/-! Ordered Hamilton multiplication on four coordinates of the completed
carrier. RealQ picks out the quaternions with star-fixed coordinates.
The algebraic identities hold even before restricting to those coordinates. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 2000000
namespace Concise.NativeQuaternion
open NativeCompletedScalarAlgebra

structure Q where
  re : Scalar
  imI : Scalar
  imJ : Scalar
  imK : Scalar

def RealQ (q : Q) : Prop :=
  star q.re=q.re ∧ star q.imI=q.imI ∧ star q.imJ=q.imJ ∧ star q.imK=q.imK

def ofScalar (a : Scalar) : Q := ⟨a,0,0,0⟩
def zero := ofScalar 0
def one := ofScalar 1

def add (p q : Q) : Q := ⟨p.re+q.re,p.imI+q.imI,p.imJ+q.imJ,p.imK+q.imK⟩
def scale (a : Scalar) (p : Q) : Q := ⟨a*p.re,a*p.imI,a*p.imJ,a*p.imK⟩
def conj (p : Q) : Q := ⟨p.re,-p.imI,-p.imJ,-p.imK⟩
def mul (p q : Q) : Q :=
  ⟨p.re*q.re-p.imI*q.imI-p.imJ*q.imJ-p.imK*q.imK,
   p.re*q.imI+p.imI*q.re+p.imJ*q.imK-p.imK*q.imJ,
   p.re*q.imJ-p.imI*q.imK+p.imJ*q.re+p.imK*q.imI,
   p.re*q.imK+p.imI*q.imJ-p.imJ*q.imI+p.imK*q.re⟩

def dot (p q : Q) : Scalar := p.re*q.re+p.imI*q.imI+p.imJ*q.imJ+p.imK*q.imK
def normSq (p : Q) : Scalar := dot p p
def cubic (p : Q) : Q := scale (normSq p) p

theorem ext {p q : Q} (hr : p.re=q.re) (hi : p.imI=q.imI) (hj : p.imJ=q.imJ)
    (hk : p.imK=q.imK) : p=q := by
  cases p; cases q; cases hr; cases hi; cases hj; cases hk; rfl

theorem star_sub (a b : Scalar) : star (a-b)=star a-star b := by
  change star (a+ -b)=_
  rw [star_add,star_neg]
  rfl

theorem real_ofScalar {a : Scalar} (ha : star a=a) : RealQ (ofScalar a) :=
  ⟨ha,star_zero,star_zero,star_zero⟩

theorem real_zero : RealQ zero := real_ofScalar star_zero
theorem real_one : RealQ one := real_ofScalar star_one

theorem real_add {p q : Q} (hp : RealQ p) (hq : RealQ q) : RealQ (add p q) := by
  simp only [RealQ,add,star_add,hp.1,hp.2.1,hp.2.2.1,hp.2.2.2,
    hq.1,hq.2.1,hq.2.2.1,hq.2.2.2,and_self]

theorem real_scale {a : Scalar} {p : Q} (ha : star a=a) (hp : RealQ p) :
    RealQ (scale a p) := by
  simp only [RealQ,scale,star_mul,ha,hp.1,hp.2.1,hp.2.2.1,hp.2.2.2,and_self]

theorem real_conj {p : Q} (hp : RealQ p) : RealQ (conj p) := by
  simp only [RealQ,conj,star_neg,hp.1,hp.2.1,hp.2.2.1,hp.2.2.2,and_self]

theorem real_mul {p q : Q} (hp : RealQ p) (hq : RealQ q) : RealQ (mul p q) := by
  simp only [RealQ,mul,star_add,star_sub,star_mul,hp.1,hp.2.1,hp.2.2.1,hp.2.2.2,
    hq.1,hq.2.1,hq.2.2.1,hq.2.2.2,and_self]

theorem real_dot {p q : Q} (hp : RealQ p) (hq : RealQ q) : star (dot p q)=dot p q := by
  simp only [dot,star_add,star_mul,hp.1,hp.2.1,hp.2.2.1,hp.2.2.2,
    hq.1,hq.2.1,hq.2.2.1,hq.2.2.2]

theorem real_cubic {p : Q} (hp : RealQ p) : RealQ (cubic p) :=
  real_scale (real_dot hp hp) hp

theorem conj_add (p q : Q) : conj (add p q)=add (conj p) (conj q) := by
  apply ext <;> simp only [conj,add] <;> grind only

theorem conj_mul (p q : Q) : conj (mul p q)=mul (conj q) (conj p) := by
  apply ext <;> simp only [conj,mul] <;> grind only

theorem conj_conj (p : Q) : conj (conj p)=p := by
  apply ext <;> simp only [conj] <;> grind only

theorem mul_assoc (p q r : Q) : mul (mul p q) r=mul p (mul q r) := by
  apply ext <;> simp only [mul] <;> grind only

theorem mul_add (p q r : Q) : mul p (add q r)=add (mul p q) (mul p r) := by
  apply ext <;> simp only [mul,add] <;> grind only

theorem add_mul (p q r : Q) : mul (add p q) r=add (mul p r) (mul q r) := by
  apply ext <;> simp only [mul,add] <;> grind only

theorem add_zero (p : Q) : add p zero=p := by
  apply ext <;> simp only [add,zero,ofScalar] <;> grind only

theorem mul_zero (p : Q) : mul p zero=zero := by
  apply ext <;> simp only [mul,zero,ofScalar] <;> grind only

theorem zero_mul (p : Q) : mul zero p=zero := by
  apply ext <;> simp only [mul,zero,ofScalar] <;> grind only

theorem conj_zero : conj zero=zero := by
  apply ext <;> simp only [conj,zero,ofScalar] <;> grind only

theorem mul_conj (p : Q) : mul p (conj p)=ofScalar (normSq p) := by
  apply ext <;> simp only [conj,mul,normSq,dot,ofScalar] <;> grind only

theorem conj_mul_self (p : Q) : mul (conj p) p=ofScalar (normSq p) := by
  apply ext <;> simp only [conj,mul,normSq,dot,ofScalar] <;> grind only

theorem normSq_conj (p : Q) : normSq (conj p)=normSq p := by
  simp only [normSq,dot,conj]
  grind only

theorem normSq_mul (p q : Q) : normSq (mul p q)=normSq p*normSq q := by
  simp only [normSq,dot,mul]
  grind only

theorem scalar_left (a : Scalar) (p : Q) : mul (ofScalar a) p=scale a p := by
  apply ext <;> simp only [mul,scale,ofScalar] <;> grind only

theorem scalar_right (a : Scalar) (p : Q) : mul p (ofScalar a)=scale a p := by
  apply ext <;> simp only [mul,scale,ofScalar] <;> grind only

theorem scale_mul (a b : Scalar) (p q : Q) :
    mul (scale a p) (scale b q)=scale (a*b) (mul p q) := by
  apply ext <;> simp only [mul,scale] <;> grind only

theorem cubic_mul (p q : Q) : cubic (mul p q)=mul (cubic p) (cubic q) := by
  unfold cubic
  rw [normSq_mul,scale_mul]

theorem cubic_conj (p : Q) : cubic (conj p)=conj (cubic p) := by
  unfold cubic
  rw [normSq_conj]
  apply ext <;> simp only [conj,scale] <;> grind only

theorem normSq_cubic (p : Q) : normSq (cubic p)=(normSq p)^3 := by
  have hs (a : Scalar) : normSq (scale a p)=a^2*normSq p := by
    simp only [normSq,dot,scale]
    grind only
  rw [cubic,hs]
  grind only

theorem re_conj_mul (p q : Q) : (mul (conj p) q).re=dot p q := by
  simp only [mul,conj,dot]
  grind only

theorem noncommuting :
    mul ⟨0,1,0,0⟩ ⟨0,0,1,0⟩ ≠ mul ⟨0,0,1,0⟩ ⟨0,1,0,0⟩ := by
  intro h
  have he := congrArg Q.imK h
  simp only [mul] at he
  have hn : (2 : Scalar)≠0 := NativeCauchyScalars.two_ne_zero
  grind only

end Concise.NativeQuaternion
