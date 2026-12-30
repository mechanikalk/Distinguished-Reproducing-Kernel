import BPClear
import BPOdd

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


variable {A B C G H R S T U V : X}

theorem bp_even_add (w : rw_marked Q e o f M D P)
    (ex : BPEven Q e o n x) (ey : BPEven Q e o n y)
    (xy : IntrinsicSum Q x y z) : BPEven Q e o n z := by
  obtain ⟨a,ha,na⟩ := ex
  obtain ⟨b,hb,nb⟩ := ey
  obtain ⟨d,ab⟩ := (an_group w).reversible.toProbeSum.total a b
  obtain ⟨_,nd,_⟩ := am_total w (ad_axis w na) d
  exact ⟨d,whole_add w ha hb ab,am_move w nd am_refl am_refl
    ((an_group w).single (ag_distrib w ab na nb nd) xy)⟩

theorem bp_whole_cube (w : rw_marked Q e o f M D P)
    (hx : Whole Q e o x) (cube : hs_cube Q e o x c) : Whole Q e o c := by
  obtain ⟨_,xx,xc⟩ := cube
  exact whole_mul w hx (whole_mul w hx hx xx) xc

/-- Read x through the signed count b. If the answer is odd, then
    after contact the new abscissa z has an odd answer at a scale
    obtained by multiplying b by an even signed count. -/
theorem bp_grow (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (prime : CountPrime Q e o n)
    (en : IntrinsicSum Q e n q) (nn : am_mul Q e o n n j) (hc : Whole Q e o c)
    (pt : FibrePoint Q e o c x y) (hit : BPContact Q e o m x y)
    (bx : am_mul Q e o b x a) (ha : Whole Q e o a) (hb : Whole Q e o b)
    (oa : ¬ BPEven Q e o n a)
    (xx : IntrinsicSum Q x x l) (lz : IntrinsicSum Q l z u) (mm : am_mul Q e o m m u) :
    ∃ g B A, BPEven Q e o n g ∧ am_mul Q e o b g B ∧
      Whole Q e o B ∧ ¬ SameRow Q B o ∧ am_mul Q e o B z A ∧
      Whole Q e o A ∧ ¬ BPEven Q e o n A := by
  have grp := an_group w
  have rn := cd_axis w prime.1
  have ra := am_star_axis w (whole_real w ha)
  have rq := count_add w (count_one w) prime.1 en
  have oq : ¬ BPEven Q e o n q := fun ev =>
    bp_odd_one w prime (bp_even_diff w ev ⟨e,.inl (count_one w),am_one_right w rn⟩ en)
  obtain ⟨A,aa,_⟩ := am_total w ra a
  obtain ⟨R,qA,_⟩ := am_total w (cd_axis w rq) A
  obtain ⟨h,S,C,H,g,v,aS,cube,cH,sum,jh,bu,t,gv,RR⟩ :=
    bp_clear w two en nn pt hit bx ra (am_star_axis w (whole_real w hc)) aa qA mm
  have hA := whole_mul w ha ha aa
  have hR := whole_mul w (.inl rq) hA qA
  have oA := bp_odd_product w prime ha ha oa oa aa
  have oR := bp_odd_product w prime (.inl rq) hA oq oA qA
  have ot := bp_odd_product w prime hR hR oR oR RR
  have hh := whole_add w (whole_mul w ha hA aS)
    (whole_mul w hc (bp_whole_cube w hb cube) cH) sum
  have hg := whole_mul w (.inl (count_mul w prime.1 prime.1 nn)) hh jh
  have eg := bp_even_times w ⟨n,.inl prime.1,nn⟩ hh jh
  obtain ⟨B,bg,_⟩ := am_total w (ad_axis w bx) g
  have gb := aq_comm w bg (ad_axis w gv)
  have hB := whole_mul w hb hg bg
  have rB := am_star_axis w (whole_real w hB)
  obtain ⟨P',ax⟩ := grp.reversible.toProbeSum.total a a
  obtain ⟨_,bl,_⟩ := am_total w (ad_axis w bx) l
  have bl' := am_move w bl am_refl am_refl (grp.single (ag_distrib w xx bx bx bl) ax)
  obtain ⟨V,gP,_⟩ := am_total w (ad_axis w gv) P'
  obtain ⟨U,Bz,_⟩ := am_total w rB z
  have left := am_compose w gb bl' gP
  have add := ag_distrib w lz left Bz (am_compose w gb bu gv)
  have hP := whole_add w ha ha ax
  have odd : ¬ BPEven Q e o n U := fun ev => ot (bp_even_add w (bp_even_times w eg hP gP) ev add)
  obtain ⟨T,vT⟩ := grp.reversible.onto V o
  have hu := whole_add w (whole_mul w hR hR RR) (whole_neg w (whole_mul w hg hP gP) vT)
    (ro_back w (an_swap w add) vT)
  refine ⟨g,B,U,eg,bg,hB,?_,Bz,hu,odd⟩
  intro bo
  have uo := (am_zero w Bz).mpr (.inl bo)
  exact odd ⟨o,.inl (rc_null am_refl),am_move w (am_zero_right w rn) am_refl am_refl (am_rev uo)⟩

#print axioms bp_even_add
#print axioms bp_whole_cube
#print axioms bp_grow
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
