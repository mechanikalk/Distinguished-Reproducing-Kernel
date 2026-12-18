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

/-- A coordinate row misses all columns when its label is absent. -/
theorem contract_miss (w : rw_marked Q e o f M D P) (all : enumeration Q o I H)
    (i : ι) (F : List ι → Scalar w) (l : List ι)
    (sep : ∀ j, List.Mem j l → i ≠ j) :
    contract (delta w all i) F l ≐ zero w := by
  revert sep
  revert F
  induction l with
  | nil => exact fun _ _ => refl (zero w)
  | cons j t ih =>
    intro F sep
    have first := chain (mc (off w all (sep j (.head t))) (refl (F t))) (mz _)
    have rest := ih (fun r => F (j :: r)) (fun k hk => sep k (.tail j hk))
    exact sub_eq (chain first (rev rest))

/-- At degree zero the diagonal coordinate rows each contribute one. -/
theorem det_zero (all : enumeration Q o I H) (A : ι → ι → Scalar w)
    (r : List ι) (nd : r.Nodup) : det all A r 0 r ≐ unit w := by
  induction r with
  | nil => exact refl (unit w)
  | cons i t ih =>
    cases nd with
    | cons sep tail =>
      have first := chain (mc (diagonal w all i) (ih tail)) (mu _)
      have rest := contract_miss w all i (fun r => det all A t 0 (i :: r)) t sep
      have idrow := chain (sc first rest) (sub_zero _)
      have gone := contract_null (A i) (F:=fun _ => zero w)
        (fun _ => refl (zero w)) (i :: t)
      exact chain (sc idrow gone) (sub_zero _)

/-- In degree greater than the row count, both parts of every
    expansion vanish, regardless of the remaining columns. -/
theorem det_vanish (all : enumeration Q o I H) (A : ι → ι → Scalar w)
    (r : List ι) (m : Nat) (gt : r.length < m) (l : List ι) :
    det all A r m l ≐ zero w := by
  revert l
  revert m
  induction r with
  | nil =>
    intro m gt l
    cases m with
    | zero => exact (Nat.not_lt_zero _ gt).elim
    | succ _ => exact refl (zero w)
  | cons i t ih =>
    intro m gt l
    cases m with
    | zero => exact (Nat.not_lt_zero _ gt).elim
    | succ n =>
      have gt' : t.length < n := Nat.le_of_succ_le_succ gt
      have idrow := contract_null (delta w all i) (F:=det all A t (n+1))
        (ih (n+1) (Nat.lt_succ_of_lt gt')) l
      have next := contract_null (A i) (F:=det all A t n) (ih n gt') l
      exact sub_eq (chain idrow (rev next))

theorem counted_contract (v : ι → Scalar w) (a : Scalar w)
    (F G : List ι → Scalar w) (h : ∀ r, a *ᵣ F r +ᵣ G r ≐ zero w) (l : List ι) :
    a *ᵣ contract v F l +ᵣ contract v G l ≐ zero w :=
  chain (ac (rev (contract_mul v a F l)) (refl _))
    (chain (rev (contract_add v (fun r => a *ᵣ F r) G l))
      (contract_null v (F:=fun r => a *ᵣ F r +ᵣ G r) h l))

/-- In the second term of the determinant expansion, the new row
    supplies the one extra possible mark. -/
theorem balance_row (m : Nat)
    (h : numeral w (m+1) *ᵣ a +ᵣ c ≐ zero w)
    (g : numeral w m *ᵣ b +ᵣ d ≐ zero w) :
    numeral w (m+1) *ᵣ (a -ᵣ b) +ᵣ (b +ᵣ (c -ᵣ d)) ≐ zero w := by
  have left : numeral w (m+1) *ᵣ a +ᵣ (b +ᵣ c) ≐ b :=
    chain (ac (refl _) (acomm b c))
      (chain (rev (aa _ _ _)) (chain (ac h (refl b)) (az b)))
  have grow : numeral w (m+1) *ᵣ b ≐ numeral w m *ᵣ b +ᵣ b :=
    chain (add_mul (numeral w m) (unit w) b) (ac (refl _) (mu b))
  have right : numeral w (m+1) *ᵣ b +ᵣ d ≐ b :=
    chain (ac grow (refl d)) (chain (aa _ _ _) (chain (ac (refl _) (acomm b d))
      (chain (rev (aa _ _ _)) (chain (ac g (refl b)) (az b)))))
  exact chain (ac (mul_sub _ _ _) (add_sub b c d))
    (chain (sum_out _ _ _ _) (sub_eq (chain left (rev right))))

/-- Marking one replaced row in degree m+1 counts every term m+1 times.
    The marked row is read with its positive sign, reversing the sign
    contributed by its replacement in the determinant. -/
theorem mark_count (all : enumeration Q o I H) (A : ι → ι → Scalar w)
    (r : List ι) (m : Nat) (l : List ι) :
    numeral w (m+1) *ᵣ det all A r (m+1) l +ᵣ mark all A A r m l ≐ zero w := by
  induction r generalizing m l with
  | nil => exact chain (ac (zm (numeral w (m+1))) (refl (zero w))) (az _)
  | cons i t ih =>
    have prev (s : List ι) :
        numeral w m *ᵣ det all A t m s +ᵣ back (mark all A A t) m s ≐ zero w := by
      cases m with
      | zero => exact chain (ac (mz (det all A t 0 s)) (refl (zero w))) (az _)
      | succ n => exact ih n s
    exact balance_row m
      (counted_contract (delta w all i) (numeral w (m+1)) (det all A t (m+1))
        (mark all A A t m) (ih m) l)
      (counted_contract (A i) (numeral w m) (det all A t m)
        (back (mark all A A t) m) prev l)

#print axioms contract_miss
#print axioms det_zero
#print axioms det_vanish
#print axioms counted_contract
#print axioms balance_row
#print axioms mark_count

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.TraceClosure
