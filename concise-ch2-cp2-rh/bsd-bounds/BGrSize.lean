import BGrBase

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

/-- Put j=i+1, s=i+2 and u=s+j. Once 2u ≤ p, the remaining
    magnitude r=x-s of any x≥p-j satisfies p≤2r≤rs. -/
theorem bgr_size (w : rw_marked Q e o f M D P)
    (hj : rc_count Q e o j) (hs : rc_count Q e o s)
    (two : IntrinsicSum Q e e q) (qs : Within Q e o q s)
    (sj : IntrinsicSum Q s j u) (uu : IntrinsicSum Q u u v)
    (vp : Within Q e o v p) (bj : IntrinsicSum Q b j p)
    (bx : Within Q e o b x) :
    ∃ r t, rc_count Q e o r ∧ IntrinsicSum Q s r x ∧
      am_mul Q e o r s t ∧ Within Q e o p t := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨m,ms⟩ := plus u s
  have mb := be_skip w (defect_assoc w ms sj uu) bj vp
  obtain ⟨a,ha,ma⟩ := within_trans w mb bx
  obtain ⟨r,ur⟩ := plus u a
  have hu := count_add w hs hj sj
  have hr := count_add w hu ha ur
  have sr := az_rotate w (an_swap w ms) ur ma
  obtain ⟨t,_,rs⟩ := cd_mul w hr hs
  obtain ⟨d,rr⟩ := plus r r
  obtain ⟨l,xj⟩ := plus x j
  have pl := bds_harmonic_add w bx (bo_inside w) bj xj
  have ru := az_rotate w (an_swap w sr) sj xj
  have ld := bds_harmonic_add w (bo_inside w) ⟨a,ha,ur⟩ ru rr
  exact ⟨r,t,hr,sr,rs,within_trans w (within_trans w pl ld)
    (be_mono w hr qs (aq_comm w ((ri_double w two).mpr rr) (cd_axis w hr)) rs)⟩

/-- The only way to leave the smaller two-sided box is through its
    negative side. The upper inequality comes from the free marks. -/
theorem bgr_cases (w : rw_marked Q e o f M D P)
    (hb : rc_count Q e o b) (bj : IntrinsicSum Q b j p)
    (bound : Box Q e o a p) (margin : ∀ t, IntrinsicSum Q a j t → Within Q e o t p) :
    Box Q e o a b ∨ ∃ x, rc_count Q e o x ∧ IntrinsicSum Q x a o ∧
      Within Q e o x p ∧ Within Q e o b x := by
  obtain ⟨x,hx,xp,ax|xa⟩ := bound
  · obtain ⟨t,aj⟩ := (an_group w).reversible.toProbeSum.total a j
    have ab := be_skip w aj bj (margin t aj)
    exact .inl ⟨a,count_move w hx (am_rev ax),ab,.inl am_refl⟩
  obtain ⟨r,hr,xb|bx⟩ := rc_distance w hx hb
  · exact .inl ⟨x,hx,⟨r,hr,xb⟩,.inr xa⟩
  exact .inr ⟨x,hx,xa,xp,⟨r,hr,bx⟩⟩

#print axioms bgr_size
#print axioms bgr_cases
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
