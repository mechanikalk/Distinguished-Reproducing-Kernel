import AbcGroups
import AbcSplitRadical

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

variable {A B C D₁ E F G H I J K L R S T U V W Y Z : X}

/-- Pull the full image of multiples back through a power map.
    No size comparison or multiplicity bound is part of the test. -/
def AbcBase (Q : X → X → Prop) (e o l n s : X) : Prop :=
  rc_count Q e o s ∧ ∀ y z, rc_count Q e o y → rpow_at Q e o y l z →
    (CountDvd Q e o n z ↔ CountDvd Q e o s y)

theorem abc_base_unique (w : rw_marked Q e o f M D P)
    (hl : rc_count Q e o l) (p : AbcBase Q e o l n s) (q : AbcBase Q e o l m t)
    (nm : SameRow Q n m) : SameRow Q s t := by
  obtain ⟨x,_,sx,_⟩ := rpow_total w (cd_axis w p.1) hl
  obtain ⟨y,_,ty,_⟩ := rpow_total w (cd_axis w q.1) hl
  apply cd_antisymm w
  · exact (p.2 t y q.1 ty).mp (cd_move w ((q.2 t y q.1 ty).mpr (cd_self w q.1))
      (am_rev nm) am_refl)
  exact (q.2 s x p.1 sx).mp (cd_move w ((p.2 s x p.1 sx).mpr (cd_self w p.1)) nm am_refl)

/-- A bound on the second product, stated separately from its construction. -/
def AbcCost (Q : X → X → Prop) (e o l n r s : X) : Prop :=
  rc_count Q e o s ∧ (¬ SameRow Q s o) ∧
  ∃ u x v, rpow_at Q e o s l u ∧ rpow_at Q e o r l x ∧ am_mul Q e o x n v ∧
    CountDvd Q e o n u ∧ CountDvd Q e o u v

theorem abc_group_cost (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (hm : rc_count Q e o m) (ml : IntrinsicSum Q m e l)
    (rad : AbcRadical Q e o n r) :
    ∃ s, AbcBase Q e o l n s ∧ AbcGroups Q e o l n s ∧ AbcCost Q e o l n r s := by
  obtain ⟨s,u,x,v,hs,ns,sl,rl,xn,nu,uv,test⟩ := abc_pack w hn nn hm ml rad
  exact ⟨s,⟨hs,test⟩,abc_groups w hn nn hm ml hs test,hs,ns,u,x,v,sl,rl,xn,nu,uv⟩

theorem abc_join_cost (w : rw_marked Q e o f M D P)
    (ab : am_mul Q e o a b n) (xy : am_mul Q e o x y r) (ij : am_mul Q e o i j s)
    (p : AbcCost Q e o l a x i) (q : AbcCost Q e o l b y j) :
    AbcCost Q e o l n r s := by
  obtain ⟨hi,ni,u,g,h,il,xl,ga,au,uh⟩ := p
  obtain ⟨hj,nj,v,k,t,jl,yl,kb,bv,vt⟩ := q
  obtain ⟨U,uv,_⟩ := am_total w (rpow_axis w il) v
  obtain ⟨G,gk,_⟩ := am_total w (ad_axis w ga) k
  obtain ⟨l',hl',ul'⟩ := uh
  obtain ⟨H,ht,_⟩ := am_total w (am_closed w ul' (cd_axis w hl')) t
  exact ⟨count_mul w hi hj ij,aq_live w ij ni nj,U,G,H,(rpow_product w ij il jl).mpr uv,
    (rpow_product w xy xl yl).mpr gk,aq_quad w ga kb gk ab ht,
    abc_dvd_product w au bv ab uv,abc_dvd_product w ⟨l',hl',ul'⟩ vt uv ht⟩

/-- Group the three entries separately and retain both divisibilities
    on the same product. Each base realizes its own divisibility test. -/
def AbcTripleGroups (Q : X → X → Prop) (e o l a b c s : X) : Prop :=
  ∃ i j k t, AbcBase Q e o l a i ∧ AbcBase Q e o l b j ∧ AbcBase Q e o l c k ∧
    AbcGroups Q e o l a i ∧ AbcGroups Q e o l b j ∧ AbcGroups Q e o l c k ∧
    am_mul Q e o i j t ∧ am_mul Q e o t k s

theorem abc_triple_cost (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r) (hm : rc_count Q e o m) (ml : IntrinsicSum Q m e l) :
    ∃ s, AbcTripleGroups Q e o l a b c s ∧ AbcCost Q e o l n r s := by
  obtain ⟨hc,nc,_⟩ := abc_positive w point
  have copy := point
  obtain ⟨ha,hb,na,nb,_,_,⟨A,ab,ac⟩,_⟩ := copy
  obtain ⟨x,ax⟩ := abc_radical_exists w ha na
  obtain ⟨y,by'⟩ := abc_radical_exists w hb nb
  obtain ⟨z,cz⟩ := abc_radical_exists w hc nc
  obtain ⟨B,xy,bz⟩ := abc_split_radical w point ax by' cz
  obtain ⟨i,bi,gi,ci⟩ := abc_group_cost w ha na hm ml ax
  obtain ⟨j,bj,gj,cj⟩ := abc_group_cost w hb nb hm ml by'
  obtain ⟨k,bk,gk,ck⟩ := abc_group_cost w hc nc hm ml cz
  obtain ⟨t,ht,ij⟩ := cd_mul w bi.1 bj.1
  obtain ⟨s,_,tk⟩ := cd_mul w ht bk.1
  exact ⟨s,⟨i,j,k,t,bi,bj,bk,gi,gj,gk,ij,tk⟩,
    abc_join_cost w ac bz tk (abc_join_cost w ab xy ij ci cj) ck⟩

#print axioms AbcBase
#print axioms abc_base_unique
#print axioms AbcCost
#print axioms abc_group_cost
#print axioms abc_join_cost
#print axioms AbcTripleGroups
#print axioms abc_triple_cost
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
