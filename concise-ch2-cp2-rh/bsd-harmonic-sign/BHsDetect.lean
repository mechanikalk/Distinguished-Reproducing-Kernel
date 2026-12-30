import BHsProper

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

/-- The same point outside the scalar axis works for all equations and depths. -/
theorem bhs_off (w : rw_marked Q e o f M D P) : ∃ z, ¬ Aligned Q e z := by
  obtain ⟨z,fr,_⟩ := frame_complete w (ap_scalar w am_unit) (am_one_live w)
  have nz : ¬ SameRow Q z o := fun zo => fr.1 ((ah_anisotropic w fr.2.2.1).mpr zo)
  exact ⟨z,fun rz => nz (ap_unique w (ap_scalar w rz) (ap_swap w fr.2.2.2 am_star_zero))⟩

theorem bhs_exclude (w : rw_marked Q e o f M D P) (off : ¬ Aligned Q e z)
    (path : BUChain Q e o A B i C) : ¬ C z := by
  intro cz
  obtain ⟨_,pt⟩ := (bu_closed w path).2.1 z cz
  exact off (zr_axis w pt.1)

/-- One excluded row suffices for the exact original span and depth.
    Signed ordinates are recovered at the same abscissae. -/
theorem bhs_detect (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (off : ¬ Aligned Q e z)
    (trial : BCeTrial Q e o A B i C F) (rat : ∀ x y, F x y → ZRational Q e o x) :
    (¬ C z ↔ BUChain Q e o A B i C) ∧
    (¬ C z ↔ ∃ G, BVPick Q e o A B i C G ∧ ∀ a, (∃ b, F a b) ↔ ∃ b, G a b) := by
  have read := bhs_proper w hA hB trial rat
  have pick : ¬ C z → ∃ G, BVPick Q e o A B i C G ∧ ∀ a, (∃ b, F a b) ↔ ∃ b, G a b :=
    fun no => read.elim (fun ok => ok) (fun bad => (no (bad.1 z)).elim)
  have chain : ¬ C z → BUChain Q e o A B i C := by
    intro no
    obtain ⟨_,g,_⟩ := pick no
    exact (bv_forget w g).1
  refine ⟨⟨chain,bhs_exclude w off⟩,pick,?_⟩
  rintro ⟨_,g,_⟩
  exact bhs_exclude w off (bv_forget w g).1

/-- The rank test uses rational abscissae alone. No input ordinate,
    coefficient, prime or growth test is needed to detect a proper trial. -/
theorem bhs_rank (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (off : ¬ Aligned Q e z) :
    BUIndependent Q e o A B i ↔
      ∃ C F, BCeTrial Q e o A B i C F ∧ (∀ x y, F x y → ZRational Q e o x) ∧ ¬ C z := by
  constructor
  · rintro ⟨C,path⟩
    obtain ⟨F,pick⟩ := bv_pick path
    refine ⟨C,F,bce_trial pick,?_,bhs_exclude w off path⟩
    intro x y mark
    obtain ⟨_,pt⟩ := (bu_closed w path).2.1 x ((bv_forget w pick).2.2 x y mark)
    exact pt.1
  rintro ⟨C,F,trial,rat,miss⟩
  exact ⟨C,(bhs_detect w hA hB off trial rat).1.mp miss⟩

#print axioms bhs_off
#print axioms bhs_exclude
#print axioms bhs_detect
#print axioms bhs_rank
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
