import RHBiRead


set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C E F U V W Z : X × X}
variable {ι : Type} {I J : ι → Prop} {α β : ι} {Y : ι → X × X}
variable {H G : (ι → X → Prop) → X → Prop}
variable {N : ι → ι → X → Prop}

/-- The matrix products are the two readings of the actual dual vector. -/
theorem bi_left (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (ry : ∀ i, I i → Aligned Q e (Y i).1) (nr : ∀ A, ¬ PacketRadical Q e o sign I Y A)
    (total : ∀ i, I i → ∃ A, BiDual Q e o sign I Y i A)
    (hi : I α) (hj : I β) (ha : BiDual Q e o sign I Y α A) (x : X) :
    IndexProduct Q e o H (BiInverse Q e o sign I Y) (fun i j => hs_form Q e o sign (Y i) (Y j)) α β x ↔
      hs_form Q e o sign A (Y β) x := by
  obtain ⟨p,q⟩ := bi_coordinates w sum ry nr total hi ha
  have read (z : X) (a : IndexProduct Q e o H (BiInverse Q e o sign I Y) (fun i j => hs_form Q e o sign (Y i) (Y j)) α β z) :=
    bi_evaluate w sum (fun _ _ _ hk => bi_single w sum ry nr hi hk)
      (ry β hj) p q a
  refine ⟨read x,?_⟩
  intro hx
  obtain ⟨z,g⟩ := index_product_total (U:=(BiInverse Q e o sign I Y)) (F:=(fun i j => hs_form Q e o sign (Y i) (Y j))) w sum
    (fun _ _ _ _ _ => bi_axis_entry w) (fun _ _ u v => bi_pair_total w ry total u v)
    (fun i j u v => hs_total w sign (ry i u) (ry j v) (Y i).2 (Y j).2) hi hj
  exact bi_relabel w sum hi g (fun _ _ _ v => v) (hs_unique w (read z g) hx)

theorem bi_right (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (ry : ∀ i, I i → Aligned Q e (Y i).1) (nr : ∀ A, ¬ PacketRadical Q e o sign I Y A)
    (total : ∀ i, I i → ∃ A, BiDual Q e o sign I Y i A)
    (hi : I α) (hj : I β) (ha : BiDual Q e o sign I Y α A) (x : X) :
    IndexProduct Q e o H (fun i j => hs_form Q e o sign (Y i) (Y j)) (BiInverse Q e o sign I Y) β α x ↔
      hs_form Q e o sign (Y β) A x := by
  obtain ⟨t,at'⟩ := hs_total w sign (hs_args w ha.2.1).1 (ry β hj) A.2 (Y β).2
  have m := (bi_left w sum ry nr total hi hj ha t).mpr at'
  have read (z : X) (b : IndexProduct Q e o H (fun i j => hs_form Q e o sign (Y i) (Y j)) (BiInverse Q e o sign I Y) β α z) :=
    hs_swap w at' (index_product_adjoint (U:=(BiInverse Q e o sign I Y)) (F:=(fun i j => hs_form Q e o sign (Y i) (Y j))) w sum
      (fun _ _ _ _ u v => bi_hermitian w sum ry nr u v)
      (fun _ _ _ _ _ _ => hs_adjoint w) hi hj m b)
  refine ⟨read x,?_⟩
  intro hx
  obtain ⟨z,g⟩ := index_product_total (U:=(fun i j => hs_form Q e o sign (Y i) (Y j))) (F:=(BiInverse Q e o sign I Y)) w sum
    (fun _ _ _ _ _ => hs_axis w) (fun i j u v => hs_total w sign (ry i u) (ry j v) (Y i).2 (Y j).2)
    (fun _ _ u v => bi_pair_total w ry total u v) hj hi
  exact bi_relabel w sum hi g (fun _ _ _ v => v) (hs_unique w (read z g) hx)

/-- A relational Kronecker delta. Both slots are tested against the same
    label, without an equality oracle on the ambient index type. -/
theorem bi_identity (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e) (sum : IndexSum Q o I H)
    (ry : ∀ i, I i → Aligned Q e (Y i).1) (nr : ∀ A, ¬ PacketRadical Q e o sign I Y A)
    (total : ∀ i, I i → ∃ A, BiDual Q e o sign I Y i A)
    (hi : I α) (hj : I β) (x : X) :
    (IndexProduct Q e o H (BiInverse Q e o sign I Y) (fun i j => hs_form Q e o sign (Y i) (Y j)) α β x ↔
      (α = β ∧ x = e) ∨ (α ≠ β ∧ x = o)) ∧
    (IndexProduct Q e o H (fun i j => hs_form Q e o sign (Y i) (Y j)) (BiInverse Q e o sign I Y) α β x ↔
      (α = β ∧ x = e) ∨ (α ≠ β ∧ x = o)) := by
  obtain ⟨A,a⟩ := total α hi
  obtain ⟨B,b⟩ := total β hj
  have left := bi_left w sum ry nr total hi hj a x
  have right := bi_right w sum ry nr total hj hi b x
  rcases bi_cases sum hi hj with eq|ne
  · subst β
    have r := hs_swap w b.2.1 am_star_one
    constructor
    · refine left.trans ⟨fun h => .inl ⟨rfl,pin (rw_exact pin am_unit) (hs_unique w h a.2.1)⟩,?_⟩
      rintro (⟨_,rfl⟩|⟨bad,_⟩)
      · exact a.2.1
      exact (bad rfl).elim
    refine right.trans ⟨fun h => .inl ⟨rfl,pin (rw_exact pin am_unit) (hs_unique w h r)⟩,?_⟩
    rintro (⟨_,rfl⟩|⟨bad,_⟩)
    · exact r
    exact (bad rfl).elim
  have l := a.2.2 β hj (Ne.symm ne)
  have r := hs_swap w (b.2.2 α hi ne) am_star_zero
  constructor
  · refine left.trans ⟨fun h => .inr ⟨ne,pin (rw_exact pin (am_null w)) (hs_unique w h l)⟩,?_⟩
    rintro (⟨bad,_⟩|⟨_,rfl⟩)
    · exact (ne bad).elim
    exact l
  refine right.trans ⟨fun h => .inr ⟨ne,pin (rw_exact pin (am_null w)) (hs_unique w h r)⟩,?_⟩
  rintro (⟨bad,_⟩|⟨_,rfl⟩)
  · exact (ne bad).elim
  exact r

#print axioms bi_left
#print axioms bi_right
#print axioms bi_identity
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
