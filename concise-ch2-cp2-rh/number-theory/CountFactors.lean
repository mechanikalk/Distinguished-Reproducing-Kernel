import CountTally

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Register one exactly when the motion sends the unit to the tested
    row. Agreement of names is never required. -/
def PrimeHit (Q : X → X → Prop) (e o q p k : X) : Prop :=
  (SameRow Q p q ∧ SameRow Q k e) ∨ ((¬ SameRow Q p q) ∧ SameRow Q k o)

def CountMultiplicity (Q : X → X → Prop) (e o q x n : X) : Prop :=
  PrimeTally Q e o (PrimeHit Q e o q) x n

def CountLength (Q : X → X → Prop) (e o x n : X) : Prop :=
  PrimeTally Q e o (fun _ k => SameRow Q k e) x n

theorem hit_weight (w : rw_marked Q e o f M D P) (q : X) :
    PrimeWeight Q e o (PrimeHit Q e o q) := by
  intro p _
  rcases hs_row_cases w p q with pq|np
  · refine ⟨e,count_one w,.inl ⟨pq,am_refl⟩,?_⟩
    rintro r l _ pr (⟨_,le⟩|⟨no,_⟩)
    · exact am_rev le
    exact (no (am_trans (am_rev pr) pq)).elim
  refine ⟨o,rc_null am_refl,.inr ⟨np,am_refl⟩,?_⟩
  rintro r l _ pr (⟨rq,_⟩|⟨_,lo⟩)
  · exact (np (am_trans pr rq)).elim
  exact am_rev lo

theorem length_weight (w : rw_marked Q e o f M D P) :
    PrimeWeight Q e o (fun _ k => SameRow Q k e) :=
  fun _ _ => ⟨e,count_one w,am_refl,fun _ _ _ _ le => am_rev le⟩

/-- Write all multiplicities along the same path. The update uses
    just the destination of the unit and the recovered sum. -/
def FactorUpdate (Q : X → X → Prop) (e o p : X) (F : X → X → Prop) (q n : X) : Prop :=
  ∃ j k, F q j ∧ PrimeHit Q e o q p k ∧ IntrinsicSum Q j k n

def CountFactorization (Q : X → X → Prop) (e o x : X) (F : X → X → Prop) : Prop :=
  ∀ S : X → (X → X → Prop) → Prop,
    (∀ a, SameRow Q a e → S a (fun _ n => SameRow Q n o)) →
    (∀ p a b G, CountMotion Q e o p a b → S a G → S b (FactorUpdate Q e o p G)) → S x F

variable {F G : X → X → Prop}

theorem factorization_exists (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o) : ∃ F, CountFactorization Q e o x F := by
  refine count_prime_induction w hx nx (fun a => ∃ F, CountFactorization Q e o a F) ?_ ?_
  · exact fun _ ae => ⟨_,fun _ base _ => base _ ae⟩
  rintro p a b hp _ _ ⟨G,t⟩ pa
  exact ⟨_,fun S base step =>
    step p a b G ((count_motion_iff w).mpr ⟨hp,pa⟩) (t S base step)⟩

theorem factorization_input (w : rw_marked Q e o f M D P)
    (t : CountFactorization Q e o x F) : rc_count Q e o x ∧ ¬ SameRow Q x o := by
  refine t (fun a _ => rc_count Q e o a ∧ ¬ SameRow Q a o) ?_ ?_
  · exact fun _ ae => ⟨count_move w (count_one w) (am_rev ae),
      fun ao => am_one_live w (am_trans (am_rev ae) ao)⟩
  intro p a b G action ha
  obtain ⟨hp,pa⟩ := (count_motion_iff w).mp action
  exact ⟨count_mul w hp.1 ha.1 pa,aq_live w pa hp.2.1 ha.2⟩

/-- A simultaneous record agrees at each coordinate with counting just
    the occurrences of that row. This also proves saturation of outputs. -/
theorem factorization_reads (w : rw_marked Q e o f M D P)
    (t : CountFactorization Q e o x F) (q n : X) :
    F q n ↔ CountMultiplicity Q e o q x n := by
  refine (t (fun a G => rc_count Q e o a ∧ ∀ j, G q j ↔ CountMultiplicity Q e o q a j)
    ?_ ?_).2 n
  · exact fun _ ae => ⟨count_move w (count_one w) (am_rev ae),
      fun _ => ⟨tally_start ae,fun h => tally_unit w h ae⟩⟩
  intro p a b G action ih
  obtain ⟨hp,pa⟩ := (count_motion_iff w).mp action
  refine ⟨count_mul w hp.1 ih.1 pa,?_⟩
  intro l
  constructor
  · rintro ⟨j,k,gj,pk,jk⟩
    exact tally_push w hp pk ((ih.2 j).mp gj) pa jk
  intro h
  obtain ⟨j,k,tj,pk,jk⟩ := tally_strip w (hit_weight w q) h hp ih.1 pa
  exact ⟨j,k,(ih.2 j).mpr tj,pk,jk⟩

theorem factorization_unique (w : rw_marked Q e o f M D P)
    (t : CountFactorization Q e o x F) (s : CountFactorization Q e o y G)
    (xy : SameRow Q x y) (q n : X) : F q n ↔ G q n :=
  ⟨fun h => (factorization_reads w s q n).mpr
    (tally_move w ((factorization_reads w t q n).mp h) xy am_refl),
   fun h => (factorization_reads w t q n).mpr
    (tally_move w ((factorization_reads w s q n).mp h) (am_rev xy) am_refl)⟩

theorem factorization_coordinate (w : rw_marked Q e o f M D P)
    (t : CountFactorization Q e o x F) (q : X) :
    ∃ n, F q n ∧ rc_count Q e o n ∧ ∀ m, F q m ↔ SameRow Q n m := by
  obtain ⟨hx,nx⟩ := factorization_input w t
  obtain ⟨n,tn⟩ := tally_exists w (hit_weight w q) hx nx
  exact ⟨n,(factorization_reads w t q n).mpr tn,tally_output w (hit_weight w q) tn,
    fun m => ⟨fun h => tally_unique w (hit_weight w q) tn ((factorization_reads w t q m).mp h),
      fun nm => (factorization_reads w t q m).mpr (tally_move w tn am_refl nm)⟩⟩

#print axioms PrimeHit
#print axioms CountMultiplicity
#print axioms CountLength
#print axioms hit_weight
#print axioms length_weight
#print axioms FactorUpdate
#print axioms CountFactorization
#print axioms factorization_exists
#print axioms factorization_input
#print axioms factorization_reads
#print axioms factorization_unique
#print axioms factorization_coordinate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
