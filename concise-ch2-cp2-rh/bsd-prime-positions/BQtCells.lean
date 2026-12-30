import BQtDecide

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- Count and sum of the new cells from the same scan. -/
theorem bqt_cells (w : rw_marked Q e o f M D P)
    (rule : BCuDouble Q e o A B x z y R S)
    (test : ∀ t, BVMarked Q e o p S t ∨ ¬ BVMarked Q e o p S t)
    (pp : am_mul Q e o p p m) (read : CountRead Q e o (BVLeft Q e o A B p R) m c u)
    (other : BARead Q e o A B p S d v) (dl : IntrinsicSum Q d l c) :
    ∃ a b, CountRead Q e o (BQtSide Q e o A B p R S) m a b ∧
      SameRow Q a l ∧ IntrinsicSum Q v b u := by
  obtain ⟨a,j,b,k,left,right,aj,bk⟩ := bqt_split (C:=BVMarked Q e o p S) w read
    (fun t _ => test t)
  have rest : CountRead Q e o (BVLeft Q e o A B p S) m j k := by
    refine bv_scan right ?_
    intro t
    constructor
    · exact fun cut => ⟨cut.1.1,cut.2⟩
    rintro ⟨hit,no⟩
    refine ⟨⟨hit,?_⟩,no⟩
    rintro ⟨f',g',fg,cell⟩
    exact no ⟨f',g',(rule f' g').mpr (.inl (.inl fg)),cell⟩
  obtain ⟨jd,kv⟩ := ba_single w (show BARead Q e o A B p S j k from ⟨m,pp,rest⟩) other
  exact ⟨a,b,left,(an_group w).cancel
    ((ag_rows w jd am_refl am_refl).mp (an_swap w aj)) dl am_refl,
    (ag_rows w kv am_refl am_refl).mp (an_swap w bk)⟩

#print axioms bqt_cells
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
