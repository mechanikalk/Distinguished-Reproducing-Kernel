import RHTraceCayley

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

variable {J : ι → Prop} {G : (ι → X → Prop) → X → Prop}

/-- The finite sum already supplies a duplicate-free list. -/
theorem all_labels (all : enumeration Q o I H) :
    ∃ r : List ι, r.Nodup ∧ ∀ i, List.Mem i r := by
  have aux : ∃ r : List ι, r.Nodup ∧ ∀ i, I i ↔ List.Mem i r := by
    refine by_insertion all.1 (fun S _ _ =>
      ∃ r : List ι, r.Nodup ∧ ∀ i, S i ↔ List.Mem i r) ?_ ?_
    · exact ⟨[],List.Pairwise.nil,fun _ => ⟨fun h => h.elim,fun h => (by cases h)⟩⟩
    rintro S F i prev fresh ⟨r,nd,cov⟩
    have sep : ∀ j, List.Mem j r → i ≠ j := by
      intro j hj eq
      subst j
      exact fresh ((cov i).mpr hj)
    refine ⟨i::r,List.Pairwise.cons sep nd,?_⟩
    intro j
    constructor
    · rintro (h|rfl)
      · exact .tail i ((cov j).mp h)
      exact .head _
    intro h
    cases h with
    | head => exact .inr rfl
    | tail _ hj => exact .inl ((cov j).mpr hj)
  obtain ⟨r,nd,cov⟩ := aux
  exact ⟨r,nd,fun i => (cov i).mp (all.2 i)⟩

theorem total_exchange (s : IndexSum Q o I H) (t : IndexSum Q o J G)
    (C : ι → ι → Scalar w) :
    total s (fun i => total t (C i)) ≐ total t (fun j => total s (fun i => C i j)) := by
  refine by_insertion s (fun _ _ r =>
    total r (fun i => total t (C i)) ≐ total t (fun j => total r (fun i => C i j)))
    (rev (total_zero t (fun _ => zero w) (fun _ _ => refl _))) ?_
  intro S F i old _ ih
  exact chain (ac ih (refl _)) (rev (total_add t (fun j => total old (fun k => C k j)) (C i)))

variable (s : enumeration Q o I H) (t : enumeration Q o J G)

/-- Diagonal comparison of two sums. No permutation of the labels
    is chosen and neither enumeration needs a preferred order. -/
theorem total_order (u : ι → Scalar w) : total s.1 u ≐ total t.1 u := by
  let C := fun i j => u i *ᵣ delta w s i j
  have row (i : ι) : total t.1 (C i) ≐ u i := by
    have pick := total_pick t.1 (C i) (t.2 i) (fun k _ ne =>
      chain (mc (refl _) (off w s (fun h => ne h.symm))) (zm _))
    exact chain pick (chain (mc (refl _) (diagonal w s i)) (um _))
  have col (j : ι) : total s.1 (fun i => C i j) ≐ u j := product_identity s (fun _ => u) j j
  exact chain (rev (total_congr s.1 (fun i _ => row i)))
    (chain (total_exchange s.1 t.1 C) (total_congr t.1 (fun j _ => col j)))

theorem powers_order (A : ι → ι → Scalar w) (m : Nat) :
    powers s A m ≐ powers t A m := by
  have step (B C : ι → ι → Scalar w) (same : ∀ i j, B i j ≐ C i j) :
      ∀ i j, steps s A B m i j ≐ steps t A C m i j := by
    induction m generalizing B C with
    | zero => exact same
    | succ n ih =>
      apply ih (product s.1 B A) (product t.1 C A)
      intro i j
      exact chain (total_order s t (fun k => B i k *ᵣ A k j))
        (total_congr t.1 (fun k _ => mc (same i k) (refl (A k j))))
  exact chain (total_order s t (fun i => steps s A A m i i))
    (total_congr t.1 (fun i _ => step A A (fun _ _ => refl _) i i))

/-- Both the order of additions and the row order in the determinant
    may vary. Newton's identities recover the same coefficient at each degree. -/
theorem coeff_order (A : ι → ι → Scalar w) (r u : List ι) (dr : r.Nodup)
    (du : u.Nodup) (cr : ∀ i, List.Mem i r) (cu : ∀ i, List.Mem i u) :
    ∀ m, coeff s A r m ≐ coeff t A u m := by
  apply from_earlier
  intro m ih
  cases m with
  | zero => exact chain (det_zero s A r dr) (rev (det_zero t A u du))
  | succ k =>
    have h : convolution (coeff s A r) (powers s A) k ≐
        convolution (coeff t A u) (powers t A) k :=
      convolution_congr (fun i hi => ih i (Nat.succ_le_succ hi)) (fun i _ => powers_order s t A i)
    exact mul_cancel (numeral_nonzero w k)
      (chain (rev (coefficient_identity (matrix_newton s A r cr) k))
        (chain (sc (refl (zero w)) h) (coefficient_identity (matrix_newton t A u cu) k)))

#print axioms all_labels
#print axioms total_exchange
#print axioms total_order
#print axioms powers_order
#print axioms coeff_order
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.TraceClosure
