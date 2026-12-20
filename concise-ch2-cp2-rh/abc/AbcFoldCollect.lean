import AbcFoldOuter
import AbcFoldInner

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c n r h : X}

/-- Put the odd summand second. The first map sends the factors ac
    and b to different summands, and the second collects their product
    in one summand. Both square descents preserve the multiplier. -/
theorem abc_fold_collect (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r) (two : IntrinsicSum Q e e h) :
    ∃ x y z m s, AbcPoint Q e o x y z m s ∧ CountDvd Q e o n x ∧
      CountDvd Q e o h x ∧ Within Q e o c z ∧
      ∀ k l i j t H, IntrinsicSum Q k e l → IntrinsicSum Q l k i →
        IntrinsicSum Q i e j → IntrinsicSum Q j i t → rc_count Q e o H →
        (¬ SameRow Q H o) → AbcEstimate Q e o z s t H → AbcEstimate Q e o c r k H := by
  have ordered : ∃ d g, AbcPoint Q e o d g c n r ∧ ¬ CountDvd Q e o h g := by
    rcases abc_one_odd w point two with ob|oa
    · exact ⟨a,b,point,ob⟩
    exact ⟨b,a,abc_point_swap w point,oa⟩
  obtain ⟨d,g,start,odd⟩ := ordered
  obtain ⟨L,A,B,Z,N,S,R,u,v,plus,dc,hu,hv,gg,LL,mid,rL,SR,even,_⟩ :=
    abc_fold_outer w start two odd
  obtain ⟨x,y,z,m,s,T,U,V,_,AB,hU,hV,_,_,ZZ,out,SZ,sT,hx,_⟩ :=
    abc_fold_inner w mid two even
  obtain ⟨hc,_,_,_,hr,nr,_⟩ := abc_positive w start
  obtain ⟨hZ,nZ,_,_,hS,nS,_⟩ := abc_positive w mid
  obtain ⟨_,_,_,_,hs,_⟩ := abc_positive w out
  obtain ⟨hd,hg,nd,_,_,_,⟨q,dg,qc⟩,_⟩ := start
  have hh := rc_succ (count_one w) two
  have twice {i j k : X} (hi : rc_count Q e o i) (ij : am_mul Q e o h i j)
      (jk : am_mul Q e o h j k) : CountDvd Q e o i k :=
    cd_trans w (show CountDvd Q e o i j from ⟨h,hh,aq_comm w ij (cd_axis w hi)⟩)
      ⟨h,hh,aq_comm w jk (cd_axis w (count_mul w hh hi ij))⟩
  have ug := am_compose w (aq_comm w dc (cd_axis w hc)) dg (aq_comm w qc (cd_axis w hc))
  have nU := abc_dvd_product w (twice (count_mul w hd hc dc) hu hv) ⟨g,hg,gg⟩ ug AB
  have nx := cd_trans w nU (twice (count_mul w mid.1 mid.2.1 AB) hU hV)
  have hL := count_add w hd hc plus
  have nL := abc_add_live w hd hc nd plus
  have cL : Within Q e o c L := ⟨d,hd,an_swap w plus⟩
  have cZ := within_trans w cL (count_square_bound w hL LL)
  refine ⟨x,y,z,m,s,out,nx,hx,within_trans w cZ (count_square_bound w hZ ZZ),?_⟩
  intro k l i j t H kl lk ij ji hH nH bound
  have first := abc_square_descent w hZ nZ hS nS hH nH hs ZZ SZ sT ij ji bound
  have second := abc_square_descent w hL nL hr nr hH nH hS LL rL SR kl lk first
  exact abc_estimate_lower w hc hL cL second

#print axioms abc_fold_collect
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
