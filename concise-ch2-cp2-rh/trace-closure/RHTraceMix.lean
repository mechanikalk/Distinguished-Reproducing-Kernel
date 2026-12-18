import RHTraceSeries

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

/-- Sum the one-row replacements by the j-th row of I - zA,
    weighting a replacement at i by B i j. -/
def fixed (all : enumeration Q o I H) (A B : ι → ι → Scalar w)
    (j : ι) (r : List ι) : Series w ι :=
  List.rec (motive:=fun _ => Series w ι) (fun _ _ => zero w)
    (fun i t F m l => B i j *ᵣ push all A j (det all A t) m l +ᵣ push all A i F m l) r

/-- A vanishing insertion stays zero as more rows are prepended. -/
theorem push_past_null (all : enumeration Q o I H) (A : ι → ι → Scalar w)
    (j i : ι) (F : Series w ι)
    (h : ∀ n t, push all A j F n t ≐ zero w)
    (m : Nat) (l : List ι) :
    push all A j (push all A i F) m l ≐ zero w := by
  have z := push_null all A i (F:=push all A j F) h m l
  exact chain (rev (za (push all A j (push all A i F) m l)))
    (chain (ac (refl _) (rev z)) (push_swap all A j i F m l))

theorem push_mem (all : enumeration Q o I H) (A : ι → ι → Scalar w)
    (j : ι) (r : List ι) (mem : List.Mem j r) (m : Nat) (l : List ι) :
    push all A j (det all A r) m l ≐ zero w := by
  revert m l
  induction r with
  | nil => cases mem
  | cons i r ih =>
    cases mem with
    | head => exact push_twice all A j (det all A r)
    | tail _ h => exact push_past_null all A j i (det all A r) (ih h)

/-- Each term of fixed already contains the j-th row. -/
theorem push_fixed (all : enumeration Q o I H) (A B : ι → ι → Scalar w)
    (j : ι) (r : List ι) (m : Nat) (l : List ι) :
    push all A j (fixed all A B j r) m l ≐ zero w := by
  revert m l
  induction r with
  | nil => exact push_null all A j (F:=fun _ _ => zero w) (fun _ _ => refl _)
  | cons i r ih =>
    intro m l
    have first := chain (push_mul all A j (B i j) (push all A j (det all A r)) m l)
      (chain (mc (refl (B i j)) (push_twice all A j (det all A r) m l)) (zm _))
    have rest := push_past_null all A j i (fixed all A B j r) ih m l
    exact chain (push_add all A j
      (fun n t => B i j *ᵣ push all A j (det all A r) n t)
      (push all A i (fixed all A B j r)) m l)
      (chain (ac first rest) (az _))

/-- Once the list contains j, only the diagonal weight survives.
    No enumeration order or distinctness proof is needed here. -/
theorem fixed_trace (all : enumeration Q o I H) (A B : ι → ι → Scalar w)
    (j : ι) (r : List ι) (mem : List.Mem j r) (m : Nat) (l : List ι) :
    fixed all A B j r m l ≐ B j j *ᵣ det all A r m l := by
  revert m l
  induction r with
  | nil => cases mem
  | cons i r ih =>
    cases mem with
    | head =>
      intro m l
      exact chain (ac (refl (B j j *ᵣ push all A j (det all A r) m l))
        (push_fixed all A B j r m l)) (za _)
    | tail _ h =>
      intro m l
      have first := chain (mc (refl (B i j)) (push_mem all A j r h m l)) (zm _)
      have rest := chain (push_congr all A i (F:=fixed all A B j r)
        (G:=fun n t => B j j *ᵣ det all A r n t) (ih h) m l)
        (push_mul all A i (B j j) (det all A r) m l)
      exact chain (ac first rest) (az _)

#print axioms fixed
#print axioms push_past_null
#print axioms push_mem
#print axioms push_fixed
#print axioms fixed_trace

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.TraceClosure
