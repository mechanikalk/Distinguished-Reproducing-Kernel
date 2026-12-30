import RHTraceRecurrence
import RHContraction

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

abbrev Series {X : Type} {Q M D P : X → X → Prop} {e o f : X}
    (w : rw_marked Q e o f M D P) (ι : Type) := Nat → List ι → Scalar w

def back (F : Series w ι) (m : Nat) : List ι → Scalar w :=
  Nat.rec (motive:=fun _ => List ι → Scalar w) (fun _ => zero w) (fun n _ => F n) m

def push (all : enumeration Q o I H) (A : ι → ι → Scalar w) (i : ι)
    (F : Series w ι) (m : Nat) (l : List ι) : Scalar w :=
  contract (delta w all i) (F m) l -ᵣ contract (A i) (back F m) l

def start (w : rw_marked Q e o f M D P) : Series w ι :=
  fun m => Nat.rec (motive:=fun _ => List ι → Scalar w) (fun _ => unit w) (fun _ _ _ => zero w) m

/-- Row expansion of the coefficients of det(I - zA). -/
def det (all : enumeration Q o I H) (A : ι → ι → Scalar w) (r : List ι) : Series w ι :=
  List.rec (motive:=fun _ => Series w ι) (start w) (fun i _ F => push all A i F) r

/-- Replace exactly one row by its row of B, with no power of z. -/
def mark (all : enumeration Q o I H) (A B : ι → ι → Scalar w) (r : List ι) : Series w ι :=
  List.rec (motive:=fun _ => Series w ι) (fun _ _ => zero w)
    (fun i t F m l => contract (B i) (det all A t m) l +ᵣ push all A i F m l) r

variable {F G : Series w ι}
variable (all : enumeration Q o I H) (A : ι → ι → Scalar w) (i : ι)

theorem push_congr (h : ∀ n t, F n t ≐ G n t) (m : Nat) (l : List ι) :
    push all A i F m l ≐ push all A i G m l := by
  have hh : ∀ t, back F m t ≐ back G m t := by
    cases m with
    | zero => exact fun _ => refl _
    | succ n => exact h n
  exact sc (contract_congr (fun j => refl (delta w all i j)) (h m) l)
    (contract_congr (fun j => refl (A i j)) hh l)

theorem push_null (h : ∀ n t, F n t ≐ zero w) (m : Nat) (l : List ι) :
    push all A i F m l ≐ zero w := by
  have hh : ∀ t, back F m t ≐ zero w := by
    cases m with
    | zero => exact fun _ => refl _
    | succ n => exact h n
  exact sub_eq (chain (contract_null (delta w all i) (h m) l)
    (rev (contract_null (A i) hh l)))

theorem push_add (F G : Series w ι) (m : Nat) (l : List ι) :
    push all A i (fun n t => F n t +ᵣ G n t) m l ≐
    push all A i F m l +ᵣ push all A i G m l := by
  have h : ∀ t, back (fun n u => F n u +ᵣ G n u) m t ≐ back F m t +ᵣ back G m t := by
    cases m with
    | zero => exact fun _ => rev (az _)
    | succ _ => exact fun _ => refl _
  exact chain (sc (contract_add (delta w all i) (F m) (G m) l)
    (chain (contract_congr (fun j => refl (A i j)) h l)
      (contract_add (A i) (back F m) (back G m) l))) (pair_sub _ _ _ _)

theorem push_mul (a : Scalar w) (F : Series w ι) (m : Nat) (l : List ι) :
    push all A i (fun n t => a *ᵣ F n t) m l ≐ a *ᵣ push all A i F m l := by
  have h : ∀ t, back (fun n u => a *ᵣ F n u) m t ≐ a *ᵣ back F m t := by
    cases m with
    | zero => exact fun _ => rev (zm _)
    | succ _ => exact fun _ => refl _
  exact chain (sc (contract_mul (delta w all i) a (F m) l)
    (chain (contract_congr (fun j => refl (A i j)) h l)
      (contract_mul (A i) a (back F m) l))) (rev (mul_sub _ _ _))

theorem push_sub (F G : Series w ι) (m : Nat) (l : List ι) :
    push all A i (fun n t => F n t -ᵣ G n t) m l ≐
    push all A i F m l -ᵣ push all A i G m l := by
  apply rev
  apply diff.mpr
  exact chain (rev (push_add all A i G (fun n t => F n t -ᵣ G n t) m l))
    (push_congr all A i (F:=fun n t => G n t +ᵣ (F n t -ᵣ G n t)) (G:=F)
      (fun n t => restore (F n t) (G n t)) m l)

theorem push_total (B : ι → Series w ι) (m : Nat) (l : List ι) :
    push all A i (fun n t => total all.1 (fun j => B j n t)) m l ≐
    total all.1 (fun j => push all A i (B j) m l) := by
  refine by_insertion all.1 (fun _ _ r =>
    push all A i (fun n t => total r (fun j => B j n t)) m l ≐
      total r (fun j => push all A i (B j) m l))
    (push_null all A i (F:=fun _ _ => zero w) (fun _ _ => refl _) m l) ?_
  intro S T j prev _ ih
  exact chain (push_add all A i (fun n t => total prev (fun j => B j n t)) (B j) m l)
    (ac ih (refl _))

theorem back_push (F : Series w ι) (m : Nat) (l : List ι) :
    back (push all A i F) m l ≐ push all A i (back F) m l := by
  cases m with
  | zero =>
    exact rev (sub_eq (chain (contract_null (delta w all i) (F:=fun _ => zero w)
      (fun _ => refl _) l) (rev (contract_null (A i) (F:=fun _ => zero w) (fun _ => refl _) l))))
  | succ _ => exact refl _

theorem push_expand (j : ι) (F : Series w ι) (m : Nat) (l : List ι) :
    push all A i (push all A j F) m l ≐
      (contract (delta w all i) (contract (delta w all j) (F m)) l -ᵣ
        contract (delta w all i) (contract (A j) (back F m)) l) -ᵣ
      (contract (A i) (contract (delta w all j) (back F m)) l -ᵣ
        contract (A i) (contract (A j) (back (back F) m)) l) :=
  sc (contract_sub (delta w all i) _ _ l)
    (chain (contract_congr (fun k => refl (A i k)) (back_push all A j F m) l)
      (contract_sub (A i) _ _ l))

theorem push_swap (j : ι) (F : Series w ι) (m : Nat) (l : List ι) :
    push all A i (push all A j F) m l +ᵣ push all A j (push all A i F) m l ≐ zero w := by
  have t := ac (push_expand all A i j F m l)
    (chain (push_expand all A j i F m l) (crossed_sub _ _ _ _))
  apply chain t
  apply chain (sum_out _ _ _ _)
  apply sub_eq
  have a := chain (sum_out _ _ _ _) (sub_eq (chain
    (swap_rows (delta w all i) (delta w all j) (F m) l)
    (rev (swap_rows (delta w all i) (A j) (back F m) l))))
  have b := chain (sum_out _ _ _ _) (sub_eq (chain
    (swap_rows (A i) (delta w all j) (back F m) l)
    (rev (swap_rows (A i) (A j) (back (back F) m) l))))
  exact chain a (rev b)

theorem push_twice (F : Series w ι) (m : Nat) (l : List ι) :
    push all A i (push all A i F) m l ≐ zero w := by
  let b := push all A i (push all A i F) m l
  have one : numeral w 1 *ᵣ b ≐ b := chain (mc (az (unit w)) (refl b)) (mu b)
  exact mul_cancel (numeral_nonzero w 1)
    (chain (add_mul (numeral w 1) (unit w) b) (chain (ac one (mu _))
      (chain (push_swap all A i i F m l) (rev (zm _)))))

#print axioms Series
#print axioms back
#print axioms push
#print axioms start
#print axioms det
#print axioms mark
#print axioms push_congr
#print axioms push_null
#print axioms push_add
#print axioms push_mul
#print axioms push_sub
#print axioms push_total
#print axioms back_push
#print axioms push_expand
#print axioms push_swap
#print axioms push_twice
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.TraceClosure
