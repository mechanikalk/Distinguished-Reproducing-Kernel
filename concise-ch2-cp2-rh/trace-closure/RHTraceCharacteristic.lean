import RHTraceNewton

set_option autoImplicit false
set_option genInjectivity false

noncomputable section
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.TraceClosure
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open TracePivot

variable {X : Type} {Q M D P : X → X → Prop} {e o f : X}
variable {w : rw_marked Q e o f M D P} {a b c d : Scalar w}
variable {ι : Type} {I : ι → Prop} {H : (ι → X → Prop) → X → Prop}

local infix:50 " ≐ " => TracePivot.eqv
local infixl:65 " +ᵣ " => TracePivot.add
local infixl:65 " -ᵣ " => TracePivot.sub
local infixl:70 " *ᵣ " => TracePivot.mul

/-- Evaluate d₀ xⁿ + d₁ xⁿ⁻¹ + ... + dₙ by descending powers. -/
def horner (x : Scalar w) (d : Nat → Scalar w) (n : Nat) : Scalar w :=
  Nat.rec (motive:=fun _ => Scalar w) (d 0) (fun k y => x *ᵣ y +ᵣ d (k+1)) n

/-- Direct Laplace expansion by rows, independently of the coefficient recursion.
    At equal row and column counts the empty expansion is the empty determinant. -/
def laplace (w : rw_marked Q e o f M D P) (B : ι → ι → Scalar w)
    (r : List ι) : List ι → Scalar w :=
  List.rec (motive:=fun _ => List ι → Scalar w) (fun _ => unit w)
    (fun i _ F => contract (B i) F) r

theorem row_sub (u v : ι → Scalar w) (F : List ι → Scalar w) (l : List ι) :
    contract (fun i => u i -ᵣ v i) F l ≐ contract u F l -ᵣ contract v F l := by
  apply rev
  apply diff.mpr
  exact chain (rev (row_add v (fun i => u i -ᵣ v i) F l))
    (contract_congr (v:=fun i => v i +ᵣ (u i -ᵣ v i)) (u:=u)
      (F:=F) (G:=F) (fun i => restore (u i) (v i)) (fun _ => refl _) l)

theorem horner_sub (x : Scalar w) (d c : Nat → Scalar w) (n : Nat) :
    horner x (fun m => d m -ᵣ c m) n ≐ horner x d n -ᵣ horner x c n := by
  induction n with
  | zero => exact refl (d 0 -ᵣ c 0)
  | succ k ih =>
    exact chain (ac (chain (mc (refl x) ih) (mul_sub _ _ _)) (refl (d (k+1) -ᵣ c (k+1))))
      (sum_out _ _ _ _)

/-- A zero leading coefficient allows one less Horner step. -/
theorem horner_back (x : Scalar w) (F : Series w ι) (n : Nat) (l : List ι) :
    horner x (fun m => back F m l) (n+1) ≐ horner x (fun m => F m l) n := by
  induction n with
  | zero => exact chain (ac (zm x) (refl (F 0 l))) (az _)
  | succ k ih => exact ac (mc (refl x) ih) (refl (F (k+1) l))

theorem horner_contract (x : Scalar w) (v : ι → Scalar w) (F : Series w ι)
    (n : Nat) (l : List ι) :
    horner x (fun m => contract v (F m) l) n ≐
      contract v (fun t => horner x (fun m => F m t) n) l := by
  induction n with
  | zero => exact refl (contract v (F 0) l)
  | succ k ih =>
    let V := fun t => horner x (fun m => F m t) k
    exact chain (ac (chain (mc (refl x) ih) (rev (contract_mul v x V l)))
      (refl (contract v (F (k+1)) l)))
      (rev (contract_add v (fun t => x *ᵣ V t) (F (k+1)) l))

/-- The coordinate row contributes one factor of x. The shifted part
    has a zero leading coefficient and contributes the negative row of A. -/
theorem horner_push (all : enumeration Q o I H) (A : ι → ι → Scalar w)
    (i : ι) (F : Series w ι) (n : Nat) (h : ∀ t, F (n+1) t ≐ zero w)
    (x : Scalar w) (l : List ι) :
    horner x (fun m => push all A i F m l) (n+1) ≐
      contract (fun j => x *ᵣ delta w all i j -ᵣ A i j)
        (fun t => horner x (fun m => F m t) n) l := by
  let V := fun t => horner x (fun m => F m t) n
  let u := delta w all i
  have left : horner x (fun m => contract u (F m) l) (n+1) ≐
      contract (fun j => x *ᵣ u j) V l :=
    chain (ac (mc (refl x) (horner_contract x u F n l)) (contract_null u (F:=F (n+1)) h l))
      (chain (za _) (rev (row_mul u x V l)))
  have right : horner x (fun m => contract (A i) (back F m) l) (n+1) ≐
      contract (A i) V l :=
    chain (horner_contract x (A i) (back F) (n+1) l)
      (contract_congr (v:=A i) (u:=A i)
        (F:=fun t => horner x (fun m => back F m t) (n+1)) (G:=V)
        (fun _ => refl _) (horner_back x F n) l)
  exact chain (horner_sub x (fun m => contract u (F m) l)
    (fun m => contract (A i) (back F m) l) (n+1))
    (chain (sc left right) (rev (row_sub (fun j => x *ᵣ u j) (A i) V l)))

theorem horner_det (all : enumeration Q o I H) (A : ι → ι → Scalar w)
    (r : List ι) (x : Scalar w) (l : List ι) :
    horner x (fun m => det all A r m l) r.length ≐
      laplace w (fun i j => x *ᵣ delta w all i j -ᵣ A i j) r l := by
  induction r generalizing l with
  | nil => exact refl (unit w)
  | cons i r ih =>
    let B := fun i j => x *ᵣ delta w all i j -ᵣ A i j
    exact chain (horner_push all A i (det all A r) r.length
      (det_vanish all A r (r.length+1) (Nat.lt_succ_self _)) x l)
      (contract_congr (v:=B i) (u:=B i)
        (F:=fun t => horner x (fun m => det all A r m t) r.length)
        (G:=laplace w B r) (fun _ => refl _) ih l)

/-- The signed coefficients in the trace recurrence evaluate to det(xI − A)
    for every scalar x, including zero, without division by x. -/
theorem characteristic (all : enumeration Q o I H) (A : ι → ι → Scalar w)
    (r : List ι) (x : Scalar w) :
    horner x (coeff all A r) r.length ≐
      laplace w (fun i j => x *ᵣ delta w all i j -ᵣ A i j) r r :=
  horner_det all A r x r

#print axioms horner
#print axioms laplace
#print axioms row_sub
#print axioms horner_sub
#print axioms horner_back
#print axioms horner_contract
#print axioms horner_push
#print axioms horner_det
#print axioms characteristic

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.TraceClosure
