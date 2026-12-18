import RHBiProduct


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

/-- The Kronecker readings characterize independence in a span with
    zero radical. Necessity uses only orthogonality to the other columns. -/
theorem bi_iff (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (ry : ∀ i, I i → Aligned Q e (Y i).1) (nr : ∀ A, ¬ PacketRadical Q e o sign I Y A) :
    BiIndependent Q e o I Y ↔ ∀ i, I i → ∃ A, BiDual Q e o sign I Y i A := by
  refine ⟨fun ind _ hi => bi_exists w sum ry nr ind hi,?_⟩
  intro total i hi dep
  obtain ⟨A,ha,one,z⟩ := total i hi
  have zero := (packet_perp (I:=fun j => I j ∧ j ≠ i) (Y:=Y) w (bi_axis w ry ha)).mp
    (fun j hj => z j hj.1 hj.2) (Y i) dep
  exact am_one_live w (hs_unique w one zero)

/-- Explicit conjugate column formula, using the inverse matrix computed
    by the two product theorems. -/
theorem bi_formula (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (ry : ∀ i, I i → Aligned Q e (Y i).1) (nr : ∀ A, ¬ PacketRadical Q e o sign I Y A)
    (total : ∀ i, I i → ∃ A, BiDual Q e o sign I Y i A)
    (hi : I α) (ha : BiDual Q e o sign I Y α A) :
    H (fun i z => ∃ b k, BiInverse Q e o sign I Y i α b ∧
        am_star Q e o b k ∧ am_mul Q e o k (Y i).1 z) A.1 ∧
    H (fun i z => ∃ b k, BiInverse Q e o sign I Y i α b ∧
        am_star Q e o b k ∧ am_mul Q e o k (Y i).2 z) A.2 := by
  obtain ⟨p,q⟩ := bi_coordinates w sum ry nr total hi ha
  constructor
  · refine index_map sum p ?_
    rintro i _ hj ⟨k,h,m⟩
    obtain ⟨b,g⟩ := bi_pair_total w ry total hj hi
    exact ⟨b,k,g,bi_hermitian w sum ry nr hj hi g h,m⟩
  refine index_map sum q ?_
  rintro i _ hj ⟨k,h,m⟩
  obtain ⟨b,g⟩ := bi_pair_total w ry total hj hi
  exact ⟨b,k,g,bi_hermitian w sum ry nr hj hi g h,m⟩

/-- The unmarked result retains both literal identity readings, even
    when other names for the same scalar have not been identified. -/
theorem bi_products (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (ry : ∀ i, I i → Aligned Q e (Y i).1) (nr : ∀ A, ¬ PacketRadical Q e o sign I Y A)
    (total : ∀ i, I i → ∃ A, BiDual Q e o sign I Y i A)
    (hi : I α) (hj : I β) :
    let B := BiInverse Q e o sign I Y
    let G := fun i j => hs_form Q e o sign (Y i) (Y j)
    IndexProduct Q e o H B G α α e ∧ IndexProduct Q e o H G B α α e ∧
    (α ≠ β → IndexProduct Q e o H B G α β o ∧ IndexProduct Q e o H G B α β o) ∧
    ∀ x y, IndexProduct Q e o H B G α β x → IndexProduct Q e o H G B α β y →
      SameRow Q x y := by
  intro B G
  obtain ⟨A,a⟩ := total α hi
  obtain ⟨C,c⟩ := total β hj
  have l := bi_left w sum ry nr total hi hi a e
  have r := bi_right w sum ry nr total hi hi a e
  refine ⟨l.mpr a.2.1,r.mpr (hs_swap w a.2.1 am_star_one),?_,?_⟩
  · intro ne
    exact ⟨(bi_left w sum ry nr total hi hj a o).mpr (a.2.2 β hj (Ne.symm ne)),
      (bi_right w sum ry nr total hj hi c o).mpr (hs_swap w (c.2.2 α hi ne) am_star_zero)⟩
  intro x y u v
  have g := (bi_left w sum ry nr total hi hj a x).mp u
  have h := (bi_right w sum ry nr total hj hi c y).mp v
  rcases bi_cases sum hi hj with eq|ne
  · subst β
    exact am_trans (hs_unique w g a.2.1) (hs_unique w (hs_swap w c.2.1 am_star_one) h)
  exact am_trans (hs_unique w g (a.2.2 β hj (Ne.symm ne)))
    (hs_unique w (hs_swap w (c.2.2 α hi ne) am_star_zero) h)

#print axioms bi_iff
#print axioms bi_formula
#print axioms bi_products
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
