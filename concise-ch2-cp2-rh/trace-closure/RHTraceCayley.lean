import RHTraceNewton
import RHTraceLabels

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

variable (all : enumeration Q o I H) (A : ι → ι → Scalar w)

/-- Left multiplication by the (j,i) matrix unit retains row i in
    position j. This property persists under right multiplication by A. -/
theorem keep_row (B C : ι → ι → Scalar w) (i j : ι)
    (h : ∀ x y, B x y ≐ delta w all x j *ᵣ C i y) (n : Nat) (x y : ι) :
    steps all A B n x y ≐ delta w all x j *ᵣ steps all A C n i y := by
  induction n generalizing B C with
  | zero => exact h x y
  | succ n ih =>
    apply ih (product all.1 B A) (product all.1 C A)
    intro u v
    exact chain (total_congr all.1 (fun k _ =>
      chain (mc (h u k) (refl (A k v))) (ma _ _ _)))
      (total_mul all.1 (delta w all u j) (fun k => C i k *ᵣ A k v))

theorem trace_entry (i j : ι) (n : Nat) :
    trace all.1 (steps all A (fun x y => delta w all x j *ᵣ delta w all i y) n) ≐
      steps all A (delta w all) n i j := by
  let u := fun k => delta w all k j *ᵣ steps all A (delta w all) n i k
  have step := keep_row all A (fun x y => delta w all x j *ᵣ delta w all i y)
    (delta w all) i j (fun _ _ => refl _) n
  have pick : total all.1 u ≐ u j := by
    apply total_pick all.1 u (all.2 j)
    intro k _ ne
    exact chain (mc (off w all ne) (refl _)) (mz _)
  exact chain (total_congr all.1 (fun k _ => step k k))
    (chain pick (chain (mc (diagonal w all j) (refl _)) (mu _)))

/-- The matrix identity itself, at degree N and after multiplying
    by any additional power. The zeroth power starts at the identity. -/
theorem cayley_hamilton (r : List ι) (cover : ∀ j, List.Mem j r)
    (m : Nat) (ge : r.length ≤ m) (i j : ι) :
    convolution (coeff all A r) (fun n => steps all A (delta w all) n i j) m ≐ zero w := by
  let B := fun x y => delta w all x j *ᵣ delta w all i y
  have h := chain (rev (mark_convolution all A B r cover m)) (mark_vanish all A B r m ge r)
  exact chain (convolution_congr (d:=coeff all A r) (c:=coeff all A r)
      (p:=fun n => steps all A (delta w all) n i j)
      (q:=fun n => trace all.1 (steps all A B n))
      (fun _ _ => refl _) (fun n _ => rev (trace_entry all A i j n))) h

/-- The positive powers used in the traces are exactly the powers
    that start at the identity, shifted by one. -/
theorem positive_steps (m : Nat) (i j : ι) :
    steps all A (delta w all) (m+1) i j ≐ steps all A A m i j := by
  have congr (B C : ι → ι → Scalar w) (h : ∀ x y, B x y ≐ C x y) :
      steps all A B m i j ≐ steps all A C m i j := by
    induction m generalizing B C with
    | zero => exact h i j
    | succ n ih =>
      exact ih (product all.1 B A) (product all.1 C A)
        (fun u v => total_congr all.1 (fun k _ => mc (h u k) (refl (A k v))))
  exact congr _ _ (identity_product w all A)

#print axioms keep_row
#print axioms trace_entry
#print axioms cayley_hamilton
#print axioms positive_steps
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.TraceClosure
