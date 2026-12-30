import BRmReturn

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

/-- Opposite signs occupy a common column. If their cells differ,
    the two quotients are complementary parts of the same prime. -/
theorem bor_cells (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (neg : IntrinsicSum Q y z o)
    (left : BVCell Q e o p x y i) (right : BVCell Q e o p x z j)
    (diff : ¬ SameRow Q i j) :
    ∃ l m a b r, IntrinsicSum Q l e i ∧ IntrinsicSum Q m e j ∧
      CountDivision Q e o p l b a ∧ CountDivision Q e o p m r a ∧ IntrinsicSum Q b r p ∧
      Smaller Q e o b p ∧ Smaller Q e o r p ∧ BVAt Q e o p y b ∧ BVAt Q e o p z r := by
  obtain ⟨a,b,⟨l,li,first⟩,ap,bp,xa,yb⟩ := left
  have nb : ¬ SameRow Q b o := by
    intro bo
    have zb := bv_diff w hp yb (bv_equal w hp am_refl) neg ((rc_add_zero w bo).mpr bo)
    obtain ⟨_,_,pp⟩ := cd_mul w hp.1 hp.1
    exact diff (bv_cell_same w hp pp ⟨a,b,⟨l,li,first⟩,ap,bp,xa,zb⟩ right)
  obtain ⟨c,r,⟨m,mj,last⟩,cp,rp,xc,zr⟩ := right
  have ac := bv_unique w hp first.2.1 last.2.1 ap cp xa xc
  have np : BVNull Q e o p p := ⟨e,e,p,count_one w,
    fun hit => bp_odd_one w hp (bhc_signed hit),.inl (count_one w),
    am_one_left,am_one_right w (cd_axis w hp.1)⟩
  obtain ⟨v,pv⟩ := (an_group w).reversible.onto p o
  have op : BVAt Q e o p o p :=
    ⟨v,pv,bv_null_diff w hp np (bv_blank w (bv_equal w hp am_refl)) pv⟩
  have sb := bp
  obtain ⟨u,hu,_,bu⟩ := bp
  have up : Smaller Q e o u p := ⟨b,first.1,nb,an_swap w bu⟩
  have ur := bv_unique w hp hu last.1 up rp (bv_diff w hp yb op neg bu) zr
  obtain ⟨hr,_,_,t,pr,tc⟩ := last
  exact ⟨l,m,a,b,r,li,mj,first,⟨hr,first.2.1,ap,t,pr,
    (ag_rows w am_refl (am_rev ac) am_refl).mp tc⟩,(ag_rows w am_refl ur am_refl).mp bu,sb,rp,yb,zr⟩

#print axioms bor_cells
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
