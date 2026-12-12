import NativeQuaternionAlgebra

/-! The compact homogeneous norm-cubic kernel on arbitrary finite rows.
The ordered contractions are evaluated on two supported slots. All other
sample coordinates are left arbitrary throughout the probe computation. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 2000000
namespace Concise.NativeQuaternion
open NativeCompletedScalarAlgebra

abbrev Vec (m : Nat) := Fin m → Q
variable {m n : Nat}

def Real (x : Vec m) : Prop := ∀ i, RealQ (x i)

def pair : {m : Nat} → Vec m → Vec m → Q
  | 0, _, _ => zero
  | _+1, x, y => add (mul (x 0) (conj (y 0))) (pair (fun i => x i.succ) (fun i => y i.succ))

def kernel (x y : Vec m) : Q := cubic (pair x y)
def product (p x q : Vec m) : Q := mul (kernel p x) (kernel x q)

theorem real_pair (x y : Vec m) (hx : Real x) (hy : Real y) : RealQ (pair x y) := by
  induction m with
  | zero => exact real_zero
  | succ m ih =>
    exact real_add (real_mul (hx 0) (real_conj (hy 0))) (ih _ _ (fun i => hx i.succ) (fun i => hy i.succ))

theorem real_kernel (x y : Vec m) (hx : Real x) (hy : Real y) : RealQ (kernel x y) :=
  real_cubic (real_pair _ _ hx hy)

theorem real_product (p x q : Vec m) (hp : Real p) (hx : Real x) (hq : Real q) :
    RealQ (product p x q) :=
  real_mul (real_kernel _ _ hp hx) (real_kernel _ _ hx hq)

theorem pair_swap (x y : Vec m) : pair y x=conj (pair x y) := by
  induction m with
  | zero => exact conj_zero.symm
  | succ m ih => rw [pair,pair,conj_add,conj_mul,conj_conj,ih]

theorem kernel_swap (x y : Vec m) : kernel y x=conj (kernel x y) := by
  unfold kernel
  rw [pair_swap x y,cubic_conj]

def left (a : Q) (x : Vec m) : Vec m := fun i => mul a (x i)

theorem pair_left (a : Q) (x y : Vec m) : pair (left a x) y=mul a (pair x y) := by
  induction m with
  | zero => exact (mul_zero a).symm
  | succ m ih =>
    rw [pair,pair,mul_add]
    exact congr (congrArg add (mul_assoc a (x 0) (conj (y 0))))
      (ih (fun i => x i.succ) (fun i => y i.succ))

theorem kernel_left (a : Q) (x y : Vec m) :
    kernel (left a x) y=mul (cubic a) (kernel x y) := by
  unfold kernel
  rw [pair_left,cubic_mul]

theorem kernel_right (a : Q) (x y : Vec m) :
    kernel x (left a y)=mul (kernel x y) (conj (cubic a)) := by
  rw [kernel_swap (left a y),kernel_left,conj_mul,← kernel_swap]

theorem product_scale (a : Q) (p x q : Vec m) :
    product p (left a x) q=scale ((normSq a)^3) (product p x q) := by
  rw [product,kernel_right,kernel_left,← mul_assoc, mul_assoc (kernel p x),
    conj_mul_self,normSq_cubic,scalar_right,product]
  apply ext <;> simp only [mul,scale] <;> grind only

def insert (n : Nat) (p q : Q) : Vec (n+2) :=
  Fin.cases p (Fin.cases q (fun _ => zero))

theorem insert_real (n : Nat) {p q : Q} (hp : RealQ p) (hq : RealQ q) : Real (insert n p q) := by
  intro i
  refine Fin.cases hp (fun j => ?_) i
  exact Fin.cases hq (fun _ => real_zero) j

theorem zero_pair (x : Vec m) : pair (fun _ => zero) x=zero := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pair,zero_mul,ih,add_zero]

theorem pair_insert (p q : Q) (x : Vec (n+2)) :
    pair (insert n p q) x=add (mul p (conj (x 0))) (mul q (conj (x 1))) := by
  rw [pair,pair]
  change add _ (add _ (pair (fun _ => zero) (fun i : Fin n => x i.succ.succ)))=_
  rw [zero_pair,add_zero]
  rfl

theorem insert_pair (p q : Q) (x : Vec (n+2)) :
    pair x (insert n p q)=add (mul (x 0) (conj p)) (mul (x 1) (conj q)) := by
  rw [pair_swap (insert n p q),pair_insert,conj_add,conj_mul,conj_mul,conj_conj,conj_conj]

theorem kernel_frame_restriction (p q : Q) (x : Vec (n+2)) :
    kernel (insert n p q) x=kernel (insert 0 p q) (insert 0 (x 0) (x 1)) ∧
    kernel x (insert n p q)=kernel (insert 0 (x 0) (x 1)) (insert 0 p q) := by
  unfold kernel
  rw [pair_insert,pair_insert,insert_pair,insert_pair p q]
  exact ⟨rfl,rfl⟩

theorem product_restriction (a b c d : Q) (x : Vec (n+2)) :
    product (insert n a b) x (insert n c d)=
      product (insert 0 a b) (insert 0 (x 0) (x 1)) (insert 0 c d) := by
  rw [product,(kernel_frame_restriction a b x).1,(kernel_frame_restriction c d x).2]
  rfl

def e (n : Nat) (t : Scalar) : Vec (n+2) := insert n one (ofScalar t)

theorem e_real (n : Nat) (t : Scalar) (ht : star t=t) : Real (e n t) :=
  insert_real n real_one (real_ofScalar ht)

def A (x : Vec (n+2)) : Scalar := normSq (x 0)
def B (x : Vec (n+2)) : Scalar := normSq (x 1)
def C (x : Vec (n+2)) : Scalar := dot (x 0) (x 1)

theorem A_real {x : Vec (n+2)} (hx : Real x) : star (A x)=A x := real_dot (hx 0) (hx 0)
theorem B_real {x : Vec (n+2)} (hx : Real x) : star (B x)=B x := real_dot (hx 1) (hx 1)
theorem C_real {x : Vec (n+2)} (hx : Real x) : star (C x)=C x := real_dot (hx 0) (hx 1)

def contraction (x : Vec (n+2)) (t : Scalar) := add (x 0) (scale t (x 1))

theorem probe_pair (x : Vec (n+2)) (t : Scalar) :
    pair x (e n t)=contraction x t := by
  rw [e,insert_pair]
  apply ext <;> simp only [contraction,add,scale,mul,one,ofScalar,conj] <;> grind only

theorem contraction_zero (x : Vec (n+2)) : contraction x 0=x 0 := by
  apply ext <;> simp only [contraction,add,scale] <;> grind only

theorem contraction_norm (x : Vec (n+2)) (t : Scalar) :
    normSq (contraction x t)=A x+2*t*C x+t^2*B x := by
  simp only [contraction,A,B,C,normSq,dot,add,scale]
  grind only

theorem contraction_dot (x : Vec (n+2)) (t : Scalar) :
    dot (x 0) (contraction x t)=A x+t*C x := by
  simp only [contraction,A,C,normSq,dot,add,scale]
  grind only

theorem product_exact (x : Vec (n+2)) (s t : Scalar) :
    product (e n s) x (e n t) =
    mul (conj (cubic (contraction x s))) (cubic (contraction x t)) := by
  rw [product,kernel_swap x (e n s)]
  unfold kernel
  rw [probe_pair,probe_pair]

theorem marker_product (x : Vec (n+2)) (t : Scalar) :
    (product (e n 0) x (e n t)).re=A x*(A x+2*t*C x+t^2*B x)*(A x+t*C x) := by
  rw [product_exact,contraction_zero,← cubic_conj,cubic,cubic,normSq_conj,
    scale_mul,contraction_norm]
  change _ * (mul (conj (x 0)) (contraction x t)).re=_
  rw [re_conj_mul,contraction_dot]
  rfl

theorem diagonal_product (x : Vec (n+2)) (t : Scalar) :
    (product (e n t) x (e n t)).re=(A x+2*t*C x+t^2*B x)^3 := by
  rw [product_exact,conj_mul_self,normSq_cubic,contraction_norm]
  rfl

theorem probe_target (n : Nat) (s t : Scalar) :
    kernel (e n s) (e n t)=ofScalar ((1+s*t)^3) := by
  have he : contraction (e n s) t=ofScalar (1+s*t) := by
    change add one (scale t (ofScalar s))=_
    apply ext <;> simp only [add,scale,one,ofScalar] <;> grind only
  rw [kernel,probe_pair,he]
  apply ext <;> simp only [cubic,normSq,dot,ofScalar,scale] <;> grind only

theorem marker_target (n : Nat) (t : Scalar) : (kernel (e n 0) (e n t)).re=1 := by
  rw [probe_target]
  change (1+0*t)^3=1
  grind only

theorem diagonal_target (n : Nat) (t : Scalar) : (kernel (e n t) (e n t)).re=(1+t^2)^3 := by
  rw [probe_target]
  change (1+t*t)^3=_
  grind only

end Concise.NativeQuaternion
