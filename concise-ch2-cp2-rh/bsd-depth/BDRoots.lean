import BDUnique
import BMRank
import BSIntercept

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


variable {g h A B C' D' E F G H J R S T U V W Y Z : X}

variable {C : X → X → X → X → X → X → X → X → X → X → Prop}

/-- The double of a parameter lies over zero on this cubic
    outside the unit field exactly at the simple trace zero. -/
theorem bd_cubic (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (seq : HVSequence Q e o i p C) (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (curve : BSDCubic Q e o K L i p n c)
    (read : BDRead Q e o x y u z) (xx : IntrinsicSum Q x x t) :
    BSDOrderOne Q o C z ↔ FibrePoint Q e o c t o ∧ ¬ UnitField Q e o t := by
  have rz := (bd_axis w read).2.2.2
  obtain ⟨xy,_,a,ya,aa⟩ := read
  have et := defect_assoc w xy ya xx
  obtain ⟨r,tn⟩ := (an_group w).reversible.toProbeSum.total t n
  have val := ap_scalar w (ad_axis w aa)
  obtain ⟨_,_,_,_,_,_,_,_,point,rat,nonrat⟩ := curve.2 a e a t r val et tn
  refine ((bm_zero w hi hp pn seq en rz).trans
    (bsd_hidden w kc lc val aa two (an_swap w en)).symm).trans ⟨?_,?_⟩
  · exact fun h => ⟨point.mpr (.inr h),nonrat h⟩
  rintro ⟨pt,nr⟩
  exact (point.mp pt).resolve_left (fun eq => nr ((rat pt).mpr eq))

/-- The two parameters have the same displacement and opposite
    nonzero first coefficients. Each expansion is unique. -/
def BDRoots (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (C : X → X → X → X → X → X → X → X → X → X → Prop) (j x y z : X) : Prop :=
  BDRead Q e o x y e z ∧ BDRead Q e o y x e z ∧
  BDKeep K L e x ∧ BDKeep K L e y ∧ Critical Q e o x ∧ Critical Q e o y ∧
  am_star Q e o x y ∧ NormAt Q e o x e ∧ ¬ SameRow Q x y ∧ ¬ am_star Q e o x x ∧
  BSDOrderOne Q o C z ∧
  (∀ u v, IntrinsicSum Q u v e → Aligned Q e u →
    (BDKeep K L e u ∧ BDKeep K L e v ↔
      (SameRow Q u x ∧ SameRow Q v y) ∨ (SameRow Q u y ∧ SameRow Q v x))) ∧
  ∃ h m l, IntrinsicSum Q y h x ∧ am_mul Q e o j h m ∧
    ¬ SameRow Q m o ∧ ¬ SameRow Q l o ∧ IntrinsicSum Q m l o ∧
    BDExpansion Q e o C x m j ∧ BDExpansion Q e o C y l j ∧
    (∀ M J, BDExpansion Q e o C x M J → SameRow Q M m ∧ SameRow Q J j) ∧
    (∀ M J, BDExpansion Q e o C y M J → SameRow Q M l ∧ SameRow Q J j)

theorem bd_roots (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (seq : HVSequence Q e o i p C) (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j) :
    ∃ x y z, BDRoots Q e o K L C j x y z := by
  have grp := an_group w
  obtain ⟨x,y,pair⟩ := sixth_pair w
  have rev := sixth_reverse w pair
  have rx := ad_axis w pair.2.2
  obtain ⟨xy,norm,ne,nr⟩ := bd_pair_star w pair
  obtain ⟨h,yh⟩ := grp.reversible.onto y x
  obtain ⟨g,hg⟩ := grp.reversible.onto h o
  have xg := ro_back w yh hg
  obtain ⟨z,hh,_⟩ := am_total w (az_diff_axis w pair.1 rx yh) h
  have read : BDRead Q e o x y e z := ⟨pair.2.1,pair.2.2,h,yh,hh⟩
  have other : BDRead Q e o y x e z := ⟨rev.2.1,rev.2.2,g,xg,bs_neg_sq w hh hg⟩
  obtain ⟨left,right⟩ := (bd_both w kc lc rx pair.2.1).mpr pair
  refine ⟨x,y,z,read,other,left,right,⟨y,xy,pair.2.1⟩,⟨x,am_star_rev w xy,rev.2.1⟩,
    xy,norm,ne,nr,(bd_order w hi hp pn seq two en nn read).mpr am_refl,?_,?_⟩
  · intro u v add ru
    refine (bd_both w kc lc ru add).trans ⟨bd_pairs w pair,?_⟩
    have rv := az_diff_axis w ru am_unit add
    rintro (⟨ux,vy⟩|⟨uy,vx⟩)
    · exact ⟨rv,add,am_move w pair.2.2 (am_rev ux) (am_rev vy) am_refl⟩
    exact ⟨rv,add,am_move w rev.2.2 (am_rev uy) (am_rev vx) am_refl⟩
  have rj := am_closed w nn (ad_axis w nn)
  have live := aq_live w nn (ri_two_live w two) (ri_two_live w two)
  obtain ⟨m,jh,_⟩ := am_total w rj h
  obtain ⟨l,jg,_⟩ := am_total w rj g
  have nm := aq_live w jh live (fun ho => ne (am_rev ((rc_add_zero w ho).mp yh)))
  have nl := aq_live w jg live (fun go => ne ((rc_add_zero w go).mp xg))
  have first := bd_expand w hi hp pn seq two en nn pair yh jh
  have last := bd_expand w hi hp pn seq two en nn rev xg jg
  exact ⟨h,m,l,yh,jh,nm,nl,ag_distrib w hg jh jg (am_zero_right w rj),first,last,
    fun _ _ => bd_unique w hi hp pn seq two en rx first,
    fun _ _ => bd_unique w hi hp pn seq two en pair.1 last⟩

#print axioms bd_cubic
#print axioms BDRoots
#print axioms bd_roots
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
