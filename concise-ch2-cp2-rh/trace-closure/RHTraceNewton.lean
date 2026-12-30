import RHTraceMix
import RHTraceDegree
import RHTracePolynomial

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

variable (all : enumeration Q o I H) (A B : ι → ι → Scalar w)

/-- Right multiplication by the recovered identity. -/
theorem product_identity (i j : ι) :
    product all.1 B (delta w all) i j ≐ B i j := by
  let u := fun k => B i k *ᵣ delta w all k j
  have pick : total all.1 u ≐ u j := by
    apply total_pick all.1 u (all.2 j)
    intro k _ ne
    exact chain (mc (refl _) (off w all ne)) (zm _)
  exact chain pick (chain (mc (refl _) (diagonal w all j)) (um _))

/-- Expand one row of B(I - zA) in the full rows of I - zA. -/
theorem marked_row (i : ι) (F : Series w ι) (m : Nat) (l : List ι) :
    contract (B i) (F m) l -ᵣ contract (product all.1 B A i) (back F m) l ≐
    total all.1 (fun j => B i j *ᵣ push all A j F m l) := by
  have idrow := chain
    (contract_congr (fun j => rev (product_identity all B i j)) (F:=F m) (G:=F m) (fun _ => refl _) l)
    (row_apply all.1 (B i) (delta w all) (F m) l)
  exact chain (sc idrow (row_apply all.1 (B i) A (back F m) l))
    (chain (rev (total_sub all.1 _ _))
      (total_congr all.1 (fun j _ => rev (mul_sub (B i j) _ _))))

theorem back_mark (i : ι) (r : List ι) (m : Nat) (l : List ι) :
    back (mark all A B (i::r)) m l ≐
      contract (B i) (back (det all A r) m) l +ᵣ
        push all A i (back (mark all A B r)) m l := by
  apply chain _ (ac (refl _) (back_push all A i (mark all A B r) m l))
  cases m with
  | zero =>
    exact rev (chain (ac (contract_null (B i) (F:=fun _ => zero w) (fun _ => refl _) l)
      (refl (zero w))) (az _))
  | succ _ => exact refl _

/-- Replace one row by B(I - zA), then sum by the source of that row. -/
theorem mark_difference (r : List ι) (m : Nat) (l : List ι) :
    mark all A B r m l -ᵣ back (mark all A (product all.1 B A) r) m l ≐
      total all.1 (fun j => fixed all A B j r m l) := by
  induction r generalizing m l with
  | nil =>
    have z : back (mark all A (product all.1 B A) []) m l ≐ zero w := by
      cases m <;> exact refl _
    exact chain (sub_eq (rev z)) (rev (total_zero all.1 _ (fun _ _ => refl _)))
  | cons i r ih =>
    let F := mark all A B r
    let G := back (mark all A (product all.1 B A) r)
    have rest := chain (rev (push_sub all A i F G m l))
      (chain (push_congr all A i (F:=fun n t => F n t -ᵣ G n t)
        (G:=fun n t => total all.1 (fun j => fixed all A B j r n t)) ih m l)
        (push_total all A i (fun j => fixed all A B j r) m l))
    have first := marked_row all A B i (det all A r) m l
    exact chain (sc (refl (mark all A B (i::r) m l))
      (back_mark all A (product all.1 B A) i r m l))
      (chain (pair_sub _ _ _ _) (chain (ac first rest) (rev (total_add all.1 _ _))))

/-- On a full list only the diagonal weights survive. This also covers
    the empty matrix. -/
theorem mark_trace (r : List ι) (cover : ∀ j, List.Mem j r) (m : Nat) (l : List ι) :
    mark all A B r m l ≐ det all A r m l *ᵣ trace all.1 B +ᵣ
      back (mark all A (product all.1 B A) r) m l := by
  let D := det all A r m l
  have eq := chain (mark_difference all A B r m l)
    (chain (total_congr all.1 (fun j _ => chain (fixed_trace all A B j r (cover j) m l)
      (mcomm (B j j) D))) (total_mul all.1 D (fun j => B j j)))
  exact rev (chain (acomm _ _) (diff.mp eq))

/-- Start at B and multiply on the right by A exactly n times. -/
def steps (n : Nat) : ι → ι → Scalar w :=
  Nat.rec (motive:=fun _ => (ι → ι → Scalar w) → ι → ι → Scalar w)
    (fun C => C) (fun _ iter C => iter (product all.1 C A)) n B

def coeff (r : List ι) (m : Nat) := det all A r m r

def powers (n : Nat) := trace all.1 (steps all A A n)

/-- All positive powers enter with the signed coefficients in reverse
    degree order. The list of columns need only agree with the row list. -/
theorem mark_convolution (r : List ι) (cover : ∀ j, List.Mem j r) (m : Nat) :
    mark all A B r m r ≐
      convolution (coeff all A r) (fun n => trace all.1 (steps all A B n)) m := by
  induction m generalizing B with
  | zero => exact chain (mark_trace all A B r cover 0 r) (za _)
  | succ m ih =>
    exact chain (mark_trace all A B r cover (m+1) r)
      (ac (refl _) (ih (product all.1 B A)))

/-- Newton's identities for every finite matrix. No spectral decomposition,
    power sum identities or characteristic polynomial are supplied. -/
theorem matrix_newton (r : List ι) (cover : ∀ j, List.Mem j r) :
    newton (coeff all A r) (powers all A) := by
  intro m
  exact chain (ac (refl _) (rev (mark_convolution all A A r cover m))) (mark_count all A r m r)

/-- Item 244. With p m indexed from the first power, the equation at
    index m recovers tr(A^(m+1)) using earlier traces. -/
theorem matrix_recurrence (r : List ι) (nd : r.Nodup) (cover : ∀ j, List.Mem j r)
    (m : Nat) (ge : r.length ≤ m) :
    powers all A m ≐ zero w -ᵣ lower (coeff all A r) (powers all A) m :=
  trace_recurrence (matrix_newton all A r cover) (det_zero all A r nd)
    (fun i hi => det_vanish all A r i hi r) ge

/-- Item 245. The first N traces determine every signed coefficient
    and every power trace for two matrices on N labels. -/
theorem matrix_finite (r : List ι) (nd : r.Nodup) (cover : ∀ j, List.Mem j r)
    (first : ∀ i, i < r.length → powers all A i ≐ powers all B i) :
    (∀ i, coeff all A r i ≐ coeff all B r i) ∧
    (∀ i, powers all A i ≐ powers all B i) := by
  have a := matrix_newton all A r cover
  have b := matrix_newton all B r cover
  have x := det_zero all A r nd
  have y := det_zero all B r nd
  have u : ∀ i, r.length < i → coeff all A r i ≐ zero w := fun i hi => det_vanish all A r i hi r
  have v : ∀ i, r.length < i → coeff all B r i ≐ zero w := fun i hi => det_vanish all B r i hi r
  exact ⟨coefficients_agree a b x y u v first,traces_agree a b x y u v first⟩

/-- Item 246. The cleared equations have integer polynomial syntax and
    the only divisions in solving for the coefficients are by 1 through N. -/
theorem matrix_polynomial (r : List ι) (nd : r.Nodup) (cover : ∀ j, List.Mem j r) :
    let d := coeff all A r
    let p := powers all A
    (∀ m, inRange (m+1) (newtonExpr m) ∧ evalExpr d p (newtonExpr m) ≐ zero w) ∧
    (∀ m, m < r.length → ∃ b, b *ᵣ numeral w (m+1) ≐ unit w ∧
      d (m+1) ≐ b *ᵣ (zero w -ᵣ convolution d p m)) ∧
    (∀ m, ∃ E, inRange r.length E ∧ evalExpr d p E ≐ p m) := by
  intro d p
  have h := matrix_newton all A r cover
  refine ⟨polynomial_newton h (det_zero all A r nd),fun m _ => coefficient_solve h m,?_⟩
  intro m
  obtain ⟨E,bound,ev⟩ := polynomial_trace w r.length m
  exact ⟨E,bound,ev d p h (det_zero all A r nd) (fun i hi => det_vanish all A r i hi r)⟩

#print axioms product_identity
#print axioms marked_row
#print axioms back_mark
#print axioms mark_difference
#print axioms mark_trace
#print axioms steps
#print axioms coeff
#print axioms powers
#print axioms mark_convolution
#print axioms matrix_newton
#print axioms matrix_recurrence
#print axioms matrix_finite
#print axioms matrix_polynomial
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.TraceClosure
