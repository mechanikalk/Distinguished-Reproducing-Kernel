import RHReachClosure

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
variable {A B C R S T U V W H G : X → X → Prop}


/-- A scalar response of degree n has exactly the label n(n+2).
    The two successive additions use the selected unit e. -/
theorem reach_degree (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    ∀ n, rc_count Q e o n →
    ∃ l m p, IntrinsicSum Q n e m ∧ IntrinsicSum Q m e p ∧ am_mul Q e o n p l ∧
      ZGrid Q e o n l ∧ ZResponse Q e o K L l (ZCoeff Q e o l) ∧
      ZDegree Q e o n (ZCoeff Q e o l) ∧
      ∀ b T, Aligned Q e b → ZResponse Q e o K L b T →
        (ZDegree Q e o n T ↔ b = l) ∧
        (ZDegree Q e o n T → ∀ j a, T j a ↔ ZCoeff Q e o l j a) := by
  intro n hn
  obtain ⟨l,grid,lab,resp,deg,_,only⟩ := zonal_grid_response w pin k' l' hn
  obtain ⟨m,p,nm,mp,np⟩ := lab
  refine ⟨l,m,p,nm,mp,np,grid,resp,deg,?_⟩
  intro b T rb law
  refine ⟨⟨fun h => (only b T rb law h).1,?_⟩,fun h => (only b T rb law h).2⟩
  rintro rfl
  exact (zresponse_degree w pin k' l' rb hn law).mpr ⟨m,p,nm,mp,np⟩

/-- Every actual grid cell has a reflected cell with reversed
    central weight. For each signed compensation the same sixth
    roots test both compensated labels. -/
theorem reach_dual (w : rw_marked Q e o f M D P) :
    ∃ i j c d n, SixCounts Q e i j c d n ∧
    ∀ l r s u v, BandCell Q e o l r s u v →
      BandCell Q e o l v u s r ∧
      ∃ a k z b t g, BandLabel Q r v a k ∧ CentralWeight Q a k z ∧
        BandLabel Q v r b k ∧ CentralWeight Q b k t ∧
        IntrinsicSum Q a b g ∧ IntrinsicSum Q g k o ∧ IntrinsicSum Q z t o ∧
        ∀ x, Whole Q e o x →
        ∃ y p q, IntrinsicSum Q x y o ∧ IntrinsicSum Q x z p ∧ IntrinsicSum Q y t q ∧
          IntrinsicSum Q p q o ∧
          (WeightTrivial Q e o p ↔ WeightMultiple Q e o n p) ∧
          (WeightTrivial Q e o q ↔ WeightMultiple Q e o n q) ∧
          (WeightTrivial Q e o p ↔ WeightTrivial Q e o q) := by
  obtain ⟨i,j,c,d,n,six⟩ := six_counts w
  refine ⟨i,j,c,d,n,six,?_⟩
  intro l r s u v cell
  obtain ⟨a,k,z,lab,wt⟩ := band_label_total w r v
  obtain ⟨b,t,g,dual,ch,ab,gk,zt⟩ := band_dual w lab wt
  obtain ⟨ha,hk⟩ := band_label_counts w cell.1 cell.2.2.2.1 lab
  obtain ⟨hb,_⟩ := band_label_counts w cell.2.2.2.1 cell.1 dual
  refine ⟨band_flip w cell,a,k,z,b,t,g,lab,wt,dual,ch,ab,gk,zt,?_⟩
  intro x hx
  obtain ⟨y,xy⟩ := (an_group w).reversible.onto x o
  obtain ⟨p,xz⟩ := (an_group w).reversible.toProbeSum.total x z
  obtain ⟨q,yt⟩ := (an_group w).reversible.toProbeSum.total y t
  have neg := raq_neg_add w xy zt xz yt
  exact ⟨y,p,q,xy,xz,yt,neg,weight_compensate w six ha hk hx wt xz,
    weight_compensate w six hb hk (whole_neg w hx xy) ch yt,weight_negate w neg⟩

#print axioms reach_degree
#print axioms reach_dual
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
