import RHTracePivot

set_option autoImplicit false
set_option genInjectivity false

noncomputable section
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.TraceClosure
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open TracePivot

variable {X : Type} {Q M D P : X → X → Prop} {e o f : X}
variable {w : rw_marked Q e o f M D P} {a b c d : Scalar w}
variable {ι : Type} {I : ι → Prop} {H : (ι → X → Prop) → X → Prop}

local infix:50 " ≐ " => eqv
local infixl:65 " +ᵣ " => add
local infixl:65 " -ᵣ " => sub
local infixl:70 " *ᵣ " => mul

/-- Subtraction of two evaluations commutes with adding two rows. -/
theorem pair_sub (a b c d : Scalar w) :
    (a +ᵣ c) -ᵣ (b +ᵣ d) ≐ (a -ᵣ b) +ᵣ (c -ᵣ d) :=
  diff.mpr (chain (medial _ _ _ _) (ac (restore _ _) (restore _ _)))

theorem crossed_sub (a b c d : Scalar w) :
    (a -ᵣ c) -ᵣ (b -ᵣ d) ≐ (a -ᵣ b) -ᵣ (c -ᵣ d) := by
  apply diff.mpr
  apply add_cancel (a:=c)
  have eq := chain (rev (aa c (b -ᵣ d) ((a -ᵣ b) -ᵣ (c -ᵣ d))))
    (ac (chain (ac (rev (restore c d)) (refl (b -ᵣ d)))
      (chain (aa d (c -ᵣ d) (b -ᵣ d))
        (chain (ac (refl d) (acomm _ _))
          (chain (rev (aa d (b -ᵣ d) (c -ᵣ d))) (ac (restore b d) (refl _)))))) (refl _))
  exact chain eq (chain (aa _ _ _) (chain (ac (refl b) (restore _ _))
    (chain (restore a b) (rev (restore a c)))))

theorem add_sub (a b c : Scalar w) : a +ᵣ (b -ᵣ c) ≐ (a +ᵣ b) -ᵣ c :=
  rev (diff.mpr (chain (rev (aa _ _ _)) (chain (ac (acomm _ _) (refl _))
    (chain (aa _ _ _) (ac (refl _) (restore _ _))))))

theorem sum_flip (a b : Scalar w) : (a -ᵣ b) +ᵣ (b -ᵣ a) ≐ zero w :=
  chain (rev (pair_sub _ _ _ _)) (sub_eq (acomm a b))

theorem sum_out (a b c d : Scalar w) :
    (a -ᵣ b) +ᵣ (c -ᵣ d) ≐ (a +ᵣ c) -ᵣ (b +ᵣ d) := rev (pair_sub _ _ _ _)

/-- Contraction by a row on a list of column labels. Removing the
    first column contributes positively. Every skip reverses the sign. -/
def contract (v : ι → Scalar w) (F : List ι → Scalar w) (l : List ι) : Scalar w :=
  List.rec (motive := fun _ => (List ι → Scalar w) → Scalar w)
    (fun _ => zero w)
    (fun i tail rec G => v i *ᵣ G tail -ᵣ rec (fun r => G (i :: r))) l F

variable {v u : ι → Scalar w} {F G : List ι → Scalar w}

theorem contract_congr (hv : ∀ i, v i ≐ u i) (h : ∀ r, F r ≐ G r) (l : List ι) :
    contract v F l ≐ contract u G l := by
  induction l generalizing F G with
  | nil => exact refl (zero w)
  | cons i l ih =>
    exact sc (mc (hv i) (h l))
      (ih (F:=fun r => F (i::r)) (G:=fun r => G (i::r)) (fun r => h (i::r)))

theorem contract_null (v : ι → Scalar w) (h : ∀ r, F r ≐ zero w) (l : List ι) :
    contract v F l ≐ zero w := by
  induction l generalizing F with
  | nil => exact refl (zero w)
  | cons i l ih =>
    have x := chain (mc (refl (v i)) (h l)) (zm _)
    exact sub_eq (chain x (rev (ih (F:=fun r => F (i::r)) (fun r => h (i::r)))))

theorem contract_empty (F : List ι → Scalar w) (l : List ι) :
    contract (fun _ => zero w) F l ≐ zero w := by
  induction l generalizing F with
  | nil => exact refl (zero w)
  | cons i l ih =>
    exact sub_eq (chain (mz (F l)) (rev (ih (fun r => F (i::r)))))

theorem contract_add (v : ι → Scalar w) (F G : List ι → Scalar w) (l : List ι) :
    contract v (fun r => F r +ᵣ G r) l ≐ contract v F l +ᵣ contract v G l := by
  induction l generalizing F G with
  | nil => exact rev (az (zero w))
  | cons i l ih =>
    exact chain (sc (distribute _ _ _) (ih (fun r => F (i::r)) (fun r => G (i::r))))
      (pair_sub _ _ _ _)

theorem contract_mul (v : ι → Scalar w) (a : Scalar w) (F : List ι → Scalar w) (l : List ι) :
    contract v (fun r => a *ᵣ F r) l ≐ a *ᵣ contract v F l := by
  induction l generalizing F with
  | nil => exact rev (zm a)
  | cons i l ih =>
    exact chain (sc (exchange _ _ _) (ih (fun r => F (i::r)))) (rev (mul_sub _ _ _))

theorem contract_sub (v : ι → Scalar w) (F G : List ι → Scalar w) (l : List ι) :
    contract v (fun r => F r -ᵣ G r) l ≐ contract v F l -ᵣ contract v G l := by
  apply rev
  apply diff.mpr
  exact chain (rev (contract_add v G (fun r => F r -ᵣ G r) l))
    (contract_congr (fun i => refl (v i)) (fun r => restore (F r) (G r)) l)

theorem row_add (v u : ι → Scalar w) (F : List ι → Scalar w) (l : List ι) :
    contract (fun i => v i +ᵣ u i) F l ≐ contract v F l +ᵣ contract u F l := by
  induction l generalizing F with
  | nil => exact rev (az (zero w))
  | cons i l ih =>
    exact chain (sc (add_mul _ _ _) (ih (fun r => F (i::r)))) (pair_sub _ _ _ _)

theorem row_mul (v : ι → Scalar w) (a : Scalar w) (F : List ι → Scalar w) (l : List ι) :
    contract (fun i => a *ᵣ v i) F l ≐ a *ᵣ contract v F l := by
  induction l generalizing F with
  | nil => exact rev (zm a)
  | cons i l ih =>
    exact chain (sc (ma _ _ _) (ih (fun r => F (i::r)))) (rev (mul_sub _ _ _))

theorem contract_head (v u : ι → Scalar w) (F : List ι → Scalar w) (i : ι) (l : List ι) :
    contract v (contract u F) (i :: l) ≐
      (v i *ᵣ contract u F l -ᵣ u i *ᵣ contract v F l) +ᵣ
        contract v (contract u (fun t => F (i::t))) l := by
  let T := contract u (fun t => F (i::t))
  have tail := chain (contract_sub v (fun r => u i *ᵣ F r) T l)
    (sc (contract_mul v (u i) F l) (refl _))
  have move (a b d : Scalar w) : a -ᵣ (b -ᵣ d) ≐ (a -ᵣ b) +ᵣ d := by
    apply diff.mpr
    exact chain (ac (refl _) (acomm _ _)) (chain (rev (aa _ _ _))
      (chain (ac (chain (acomm _ _) (restore b d)) (refl _)) (restore a b)))
  exact chain (sc (refl _) tail) (move _ _ _)

/-- Two contractions with the same row vanish. This cancellation
    is done directly, with no appeal to division by two. -/
theorem repeat_row (v : ι → Scalar w) (F : List ι → Scalar w) (l : List ι) :
    contract v (contract v F) l ≐ zero w := by
  induction l generalizing F with
  | nil => exact refl (zero w)
  | cons i l ih =>
    exact chain (contract_head v v F i l)
      (chain (ac (sub_eq (refl _)) (ih (fun t => F (i::t)))) (az _))

theorem swap_rows (v u : ι → Scalar w) (F : List ι → Scalar w) (l : List ι) :
    contract v (contract u F) l +ᵣ contract u (contract v F) l ≐ zero w := by
  induction l generalizing F with
  | nil => exact az (zero w)
  | cons i l ih =>
    exact chain (ac (contract_head v u F i l) (contract_head u v F i l))
      (chain (medial _ _ _ _) (chain (ac (sum_flip _ _) (ih (fun t => F (i::t)))) (az _)))

theorem contract_total (s : IndexSum Q o I H) (v : ι → Scalar w) (B : ι → List ι → Scalar w)
    (l : List ι) : contract v (fun t => total s (fun i => B i t)) l ≐
      total s (fun i => contract v (B i) l) := by
  refine by_insertion s (fun _ _ r => contract v (fun t => total r (fun i => B i t)) l ≐
    total r (fun i => contract v (B i) l)) (contract_null v (F:=fun _ => zero w) (fun _ => refl _) l) ?_
  intro S T i prev _ ih
  exact chain (contract_add v (fun t => total prev (fun j => B j t)) (B i) l) (ac ih (refl _))

theorem row_total (s : IndexSum Q o I H) (B : ι → ι → Scalar w)
    (F : List ι → Scalar w) (l : List ι) :
    contract (fun t => total s (fun i => B i t)) F l ≐ total s (fun i => contract (B i) F l) := by
  refine by_insertion s (fun _ _ r => contract (fun t => total r (fun i => B i t)) F l ≐
    total r (fun i => contract (B i) F l)) (contract_empty F l) ?_
  intro S T i prev _ ih
  exact chain (row_add (fun t => total prev (fun j => B j t)) (B i) F l) (ac ih (refl _))

theorem row_apply (s : IndexSum Q o I H) (v : ι → Scalar w) (B : ι → ι → Scalar w)
    (F : List ι → Scalar w) (l : List ι) :
    contract (fun t => total s (fun i => v i *ᵣ B i t)) F l ≐
      total s (fun i => v i *ᵣ contract (B i) F l) :=
  chain (row_total s (fun i t => v i *ᵣ B i t) F l)
    (total_congr s (fun i _ => row_mul (B i) (v i) F l))

#print axioms pair_sub
#print axioms crossed_sub
#print axioms add_sub
#print axioms sum_flip
#print axioms sum_out
#print axioms contract
#print axioms contract_congr
#print axioms contract_null
#print axioms contract_empty
#print axioms contract_add
#print axioms contract_mul
#print axioms contract_sub
#print axioms row_add
#print axioms row_mul
#print axioms contract_head
#print axioms repeat_row
#print axioms swap_rows
#print axioms contract_total
#print axioms row_total
#print axioms row_apply
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.TraceClosure
