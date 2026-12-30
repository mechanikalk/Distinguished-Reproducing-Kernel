import BUlReturn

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

/-- The cross difference of two bounded fractions with a common reading
    vanishes at the prime. It fits inside twice the square of the bound,
    so a larger prime forces the original rows to agree. -/
theorem bce_separate (w : rw_marked Q e o f M D P) {f₁ : X}
    (hp : CountPrime Q e o p) (_hr : rc_count Q e o r)
    (rr : am_mul Q e o r r q) (qq : IntrinsicSum Q q q t) (small : Smaller Q e o t p)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (dr : Within Q e o d r)
    (dx : am_mul Q e o d x u) (ar : Box Q e o u r)
    (hf : rc_count Q e o f₁) (nf : ¬ SameRow Q f₁ o) (fr : Within Q e o f₁ r)
    (fy : am_mul Q e o f₁ y v) (br : Box Q e o v r)
    (xa : BVAt Q e o p x a) (ya : BVAt Q e o p y a) :
    SameRow Q x y := by
  obtain ⟨z,yz⟩ := (an_group w).reversible.onto y x
  have aa : IntrinsicSum Q a o a := (rc_add_zero w am_refl).mpr am_refl
  have null := bv_blank w (bv_diff w hp ya xa yz aa)
  obtain ⟨n,hn,df⟩ := cd_mul w hd hf
  obtain ⟨l,fu,_⟩ := am_total w (cd_axis w hf) u
  obtain ⟨k,dv,_⟩ := am_total w (cd_axis w hd) v
  obtain ⟨m,nz,_⟩ := am_total w (cd_axis w hn) z
  have nx := am_compose w (aq_comm w df (cd_axis w hf)) dx fu
  have ny := am_compose w df fy dv
  have left := bq_box_mul w (be_extent w fr (be_self w hf)) ar fu rr
  have right := bq_box_mul w (be_extent w dr (be_self w hd)) br dv rr
  have size := bq_box_diff w left right (an_swap w (ag_distrib w yz ny nz nx)) qq
  have mo := bgd_blank w hp size small (bv_null_scale w (.inl hn) null nz)
  have zo := ((am_zero w nz).mp mo).resolve_left (aq_live w df nd nf)
  exact am_rev ((rc_add_zero w zo).mp yz)

#print axioms bce_separate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
