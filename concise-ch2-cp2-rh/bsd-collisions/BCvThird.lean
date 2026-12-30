import BCvCubic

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

/-- The third abscissa is the representative of the negative sum. -/
theorem bcv_complement (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hl : rc_count Q e o l) :
    ∃ z r, rc_count Q e o z ∧ Smaller Q e o z p ∧ IntrinsicSum Q l z r ∧
      BVNull Q e o p r := by
  have grp := an_group w
  obtain ⟨a,la⟩ := grp.reversible.onto l o
  have pe : ¬ CountDvd Q e o p e := fun hit => bp_odd_one w hp (bhc_signed hit)
  obtain ⟨z,hz,zp,_,za,nt⟩ := bv_reduce w hp (count_one w) pe
    (whole_neg w (.inl hl) la) am_one_left
  obtain ⟨r,lz⟩ := grp.reversible.toProbeSum.total l z
  have no := bv_blank w (bv_equal w hp am_refl)
  exact ⟨z,r,hz,zp,lz,bv_null_diff w hp nt no (an_swap w (defect_assoc w lz za la))⟩

/-- When x+y+z vanishes at the prime, replacing y by z keeps the
    divided difference null, including on the diagonal. -/
theorem bcv_third_step (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hy : rc_count Q e o y) (hz : rc_count Q e o z)
    (xy : IntrinsicSum Q x y l) (lz : IntrinsicSum Q l z r) (nr : BVNull Q e o p r)
    (old : BCuQuot Q e o A x y h) (nh : BVNull Q e o p h)
    (new : BCuQuot Q e o A x z k) : BVNull Q e o p k := by
  obtain ⟨g,yg⟩ := (an_group w).reversible.onto y z
  have hg := bpo_diff w (.inl hz) (.inl hy) (an_swap w yg)
  obtain ⟨_,gr,_⟩ := am_total w (am_star_axis w (whole_real w hg)) r
  exact bv_null_add w hp nh (bv_null_scale w hg nr gr)
    (bcu_quot_step w old new xy lz yg gr)

/-- Two distinct representatives at a common cubic reading give
    either a diagonal pair or a third distinct representative. -/
theorem bcv_third (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (xp : Smaller Q e o x p) (yp : Smaller Q e o y p)
    (xt : BCvValue Q e o A B p x t) (yt : BCvValue Q e o A B p y t)
    (ne : ¬ SameRow Q x y) :
    BCvPair Q e o A p x y ∧ (BCvPair Q e o A p x x ∨ BCvPair Q e o A p y y ∨
      ∃ z, rc_count Q e o z ∧ Smaller Q e o z p ∧ BCvValue Q e o A B p z t ∧
        ¬ SameRow Q z x ∧ ¬ SameRow Q z y) := by
  obtain ⟨h,form⟩ := bcu_quot w (cd_axis w hx) (cd_axis w hy) A
  have nh := bcv_cubic_factor w hp hA hx hy xp yp xt yt ne form
  refine ⟨bcv_expand w form nh,?_⟩
  obtain ⟨l,xy⟩ := (an_group w).reversible.toProbeSum.total x y
  obtain ⟨z,r,hz,zp,lz,nr⟩ := bcv_complement w hp (count_add w hx hy xy)
  rcases hs_row_cases w z x with zx|nx
  · obtain ⟨_,diag⟩ := bcu_quot w (cd_axis w hx) (cd_axis w hx) A
    have lx := (ag_rows w am_refl zx am_refl).mp lz
    exact .inl (bcv_expand w diag (bcv_third_step w hp hy hx xy lx nr form nh diag))
  rcases hs_row_cases w z y with zy|ny
  · obtain ⟨_,rev⟩ := bcu_quot w (cd_axis w hy) (cd_axis w hx) A
    have norm := bcv_cubic_factor w hp hA hy hx yp xp yt xt (fun eq => ne (am_rev eq)) rev
    obtain ⟨_,diag⟩ := bcu_quot w (cd_axis w hy) (cd_axis w hy) A
    have ly := (ag_rows w am_refl zy am_refl).mp lz
    exact .inr (.inl (bcv_expand w diag
      (bcv_third_step w hp hx hy (an_swap w xy) ly nr rev norm diag)))
  obtain ⟨_,next⟩ := bcu_quot w (cd_axis w hx) (cd_axis w hz) A
  have nk := bcv_third_step w hp hy hz xy lz nr form nh next
  exact .inr (.inr ⟨z,hz,zp,bcv_cubic_back w hp hA hB hx hz xt next nk,nx,ny⟩)

#print axioms bcv_complement
#print axioms bcv_third_step
#print axioms bcv_third
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
