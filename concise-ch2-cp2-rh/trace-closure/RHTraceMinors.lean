import RHTraceCharacteristic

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

/-- Apply n changes of sign without using an integer type. -/
def signs (n : Nat) (a : Scalar w) : Scalar w :=
  Nat.rec (motive:=fun _ => Scalar w) a (fun _ b => zero w -ᵣ b) n

theorem signs_congr (n : Nat) (h : a ≐ b) : signs n a ≐ signs n b := by
  induction n with
  | zero => exact h
  | succ _ ih => exact sc (refl _) ih

theorem signs_cancel (n : Nat) (h : signs n a ≐ signs n b) : a ≐ b := by
  induction n with
  | zero => exact h
  | succ m ih =>
    apply ih
    apply add_cancel (a:=zero w -ᵣ signs m a)
    exact chain (acomm _ _) (chain (restore _ _)
      (rev (chain (acomm _ _) (chain (ac (refl _) h) (restore _ _)))))

theorem signs_add (n : Nat) (a b : Scalar w) :
    signs n (a +ᵣ b) ≐ signs n a +ᵣ signs n b := by
  induction n with
  | zero => exact refl _
  | succ m ih => exact chain (sc (rev (az (zero w))) ih) (pair_sub _ _ _ _)

theorem signs_zero (n : Nat) : signs n (zero w) ≐ zero w := by
  induction n with
  | zero => exact refl _
  | succ _ ih => exact sub_eq (rev ih)

theorem signs_contract (n : Nat) (v : ι → Scalar w) (F : List ι → Scalar w) (l : List ι) :
    contract v (fun t => signs n (F t)) l ≐ signs n (contract v F l) := by
  induction n with
  | zero => exact refl _
  | succ m ih =>
    exact chain (contract_sub v (fun _ => zero w) (fun t => signs m (F t)) l)
      (sc (contract_null v (F:=fun _ => zero w) (fun _ => refl _) l) ih)

variable (A : ι → ι → Scalar w)

/-- Leave the tail of a Laplace expansion open. -/
def rows (p : List ι) (F : List ι → Scalar w) : List ι → Scalar w :=
  List.rec (motive:=fun _ => List ι → Scalar w) F (fun i _ G => contract (A i) G) p

theorem rows_null (p : List ι) (F : List ι → Scalar w) (h : ∀ l, F l ≐ zero w) :
    ∀ l, rows A p F l ≐ zero w := by
  induction p with
  | nil => exact h
  | cons i p ih => exact contract_null (A i) (F:=rows A p F) ih

theorem rows_sub (p : List ι) (F G : List ι → Scalar w) (l : List ι) :
    rows A p (fun t => F t -ᵣ G t) l ≐ rows A p F l -ᵣ rows A p G l := by
  induction p generalizing l with
  | nil => exact refl _
  | cons i p ih =>
    exact chain (contract_congr (fun j => refl (A i j)) ih l)
      (contract_sub (A i) (rows A p F) (rows A p G) l)

theorem rows_last (p : List ι) (i : ι) (F : List ι → Scalar w) (l : List ι) :
    rows A p (contract (A i) F) l ≐ rows A (p ++ [i]) F l := by
  induction p generalizing l with
  | nil => exact refl _
  | cons j p ih => exact contract_congr (fun k => refl (A j k)) ih l

theorem rows_move (p : List ι) (v : ι → Scalar w) (F : List ι → Scalar w) (l : List ι) :
    contract v (rows A p F) l ≐ signs p.length (rows A p (contract v F) l) := by
  induction p generalizing l with
  | nil => exact refl _
  | cons i p ih =>
    have flip := diff.mpr (swap_rows (A i) v (rows A p F) l)
    exact chain (rev flip) (sc (refl _) (chain (contract_congr (fun k => refl (A i k)) ih l)
      (signs_contract p.length (A i) (rows A p (contract v F)) l)))

variable (all : enumeration Q o I H)

theorem skip_column (w : rw_marked Q e o f M D P) (all : enumeration Q o I H)
    (i : ι) (p t : List ι) (left : ∀ j, List.Mem j p → i ≠ j)
    (right : ∀ j, List.Mem j t → i ≠ j) (F : List ι → Scalar w) :
    contract (delta w all i) F (p ++ i::t) ≐ signs p.length (F (p ++ t)) := by
  induction p generalizing F with
  | nil =>
    exact chain (sc (chain (mc (diagonal w all i) (refl _)) (mu _))
      (contract_miss w all i (fun r => F (i::r)) t right)) (sub_zero _)
  | cons j p ih =>
    exact sc (chain (mc (off w all (left j (.head _))) (refl _)) (mz _))
      (ih (fun k h => left k (.tail j h)) (fun r => F (j::r)))

/-- Moving an unchanged coordinate row to the front and deleting its
    column incur the same sign. Thus the principal minor has positive sign. -/
theorem delete_coordinate (i : ι) (p t : List ι) (left : ∀ j, List.Mem j p → i ≠ j)
    (right : ∀ j, List.Mem j t → i ≠ j) (F : List ι → Scalar w) :
    rows A p (contract (delta w all i) F) (p ++ i::t) ≐ rows A p F (p ++ t) :=
  signs_cancel p.length (chain (rev (rows_move A p (delta w all i) F _))
    (skip_column w all i p t left right (rows A p F)))

theorem snoc_tail (p : List ι) (i : ι) (t : List ι) :
    (p ++ [i]) ++ t = p ++ i::t := by
  induction p with
  | nil => rfl
  | cons j _ ih => exact congrArg (List.cons j) ih

theorem snoc_sep {i j : ι} (p : List ι) (h : ∀ k, List.Mem k p → j ≠ k)
    (ne : j ≠ i) : ∀ k, List.Mem k (p ++ [i]) → j ≠ k := by
  induction p with
  | nil =>
    intro k hk
    cases hk with
    | head => exact ne
    | tail _ hm => cases hm
  | cons a p ih =>
    intro k hk
    cases hk with
    | head => exact h a (.head _)
    | tail _ hm => exact ih (fun b hb => h b (.tail a hb)) k hm

/-- Choose exactly m more labels from the remaining list r. Append
    each chosen label to the list p used for both rows and columns. -/
def principal (r : List ι) (p : List ι) (m : Nat) : Scalar w :=
  List.rec (motive:=fun _ => List ι → Nat → Scalar w)
    (fun q n => Nat.rec (motive:=fun _ => Scalar w) (laplace w A q q) (fun _ _ => zero w) n)
    (fun i _ recu q n => recu q n +ᵣ
      Nat.rec (motive:=fun _ => Scalar w) (zero w) (fun k _ => recu (q ++ [i]) k) n)
    r p m

theorem rows_unit (p l : List ι) :
    rows A p (fun _ => unit w) l ≐ laplace w A p l := by
  induction p generalizing l with
  | nil => exact refl _
  | cons i _ ih => exact contract_congr (fun j => refl (A i j)) ih l

theorem minor_step (n : Nat) (a b : Scalar w) :
    signs (n+1) a -ᵣ signs n b ≐ signs (n+1) (a +ᵣ b) := by
  have q : ∀ c d : Scalar w, (zero w -ᵣ c) -ᵣ d ≐ zero w -ᵣ (c +ᵣ d) := by
    intro c d
    apply rev
    exact diff.mpr (chain (aa c d _) (chain (ac (refl _) (restore _ _)) (restore _ _)))
  exact chain (q _ _) (sc (refl _) (rev (signs_add n a b)))

theorem minor_expansion (r : List ι) (nd : r.Nodup) (p : List ι)
    (apart : ∀ i, List.Mem i r → ∀ j, List.Mem j p → i ≠ j) (m : Nat) :
    rows A p (det all A r m) (p ++ r) ≐ signs m (principal A r p m) := by
  induction r generalizing m p with
  | nil =>
    have endp : p ++ [] = p := by
      induction p with
      | nil => rfl
      | cons i _ ih => exact congrArg (List.cons i) (ih (fun _ h => by cases h))
    cases m with
    | zero =>
      change rows A p (fun _ => unit w) (p ++ []) ≐ laplace w A p p
      rw [endp]
      exact rows_unit A p p
    | succ n =>
      exact chain (rows_null A p (fun _ => zero w) (fun _ => refl _) _)
        (rev (signs_zero (w:=w) (n+1)))
  | cons i t ih =>
    cases nd with
    | cons sep tail =>
      have skip := chain (delete_coordinate A all i p t (apart i (.head _)) sep (det all A t m))
        (ih tail p (fun j hj => apart j (.tail i hj)) m)
      apply chain (rows_sub A p (contract (delta w all i) (det all A t m))
        (contract (A i) (back (det all A t) m)) _)
      cases m with
      | zero =>
        have z := rows_null A p (contract (A i) (fun _ => zero w))
          (contract_null (A i) (F:=fun _ => zero w) (fun _ => refl _)) (p ++ i::t)
        exact chain (sc skip z) (chain (sub_zero _) (rev (za _)))
      | succ n =>
        have fresh : ∀ j, List.Mem j t → ∀ k, List.Mem k (p ++ [i]) → j ≠ k :=
          fun j hj => snoc_sep p (apart j (.tail i hj)) (fun e => sep j hj e.symm)
        have take := ih tail (p ++ [i]) fresh n
        rw [snoc_tail] at take
        exact chain (sc skip (chain (rows_last A p i (det all A t n) _) take))
          (minor_step n _ _)

/-- The signed characteristic coefficient D_m is (-1)^m times the
    sum of principal minors of size m, with the original order retained. -/
theorem principal_coefficient (r : List ι) (nd : r.Nodup) (m : Nat) :
    coeff all A r m ≐ signs m (principal A r [] m) :=
  minor_expansion A all r nd [] (fun _ _ _ h => by cases h) m

#print axioms signs
#print axioms signs_congr
#print axioms signs_cancel
#print axioms signs_add
#print axioms signs_zero
#print axioms signs_contract
#print axioms rows
#print axioms rows_null
#print axioms rows_sub
#print axioms rows_last
#print axioms rows_move
#print axioms skip_column
#print axioms delete_coordinate
#print axioms snoc_tail
#print axioms snoc_sep
#print axioms principal
#print axioms rows_unit
#print axioms minor_step
#print axioms minor_expansion
#print axioms principal_coefficient
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.TraceClosure
