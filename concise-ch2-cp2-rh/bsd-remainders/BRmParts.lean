import BSmReturn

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

/-- Complete copies of the old total before the last block of length d.
    The preceding count is taken to be zero at a zero quotient. -/
def BRmPast (Q : X → X → Prop) (e o : X) (G : X → X → Prop) (n d x : X) : Prop :=
  ∃ i q r a, rc_count Q e o i ∧ ((SameRow Q i o ∧ SameRow Q q o) ∨ IntrinsicSum Q i e q) ∧
    CountDivision Q e o d n q r ∧ BOTotal Q e o G i a ∧ am_mul Q e o d a x

/-- The last first sum occurs once more than the remainder. -/
def BRmEnd (Q : X → X → Prop) (e o : X) (G : X → X → Prop) (n d y : X) : Prop :=
  ∃ q r t u, CountDivision Q e o d n q r ∧ IntrinsicSum Q r e t ∧
    BOScan Q e o G o q u ∧ am_mul Q e o t u y

/-- Read the two parts directly from the same spacing observation. -/
theorem brm_parts (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hn : rc_count Q e o n) (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (hit : BKAt Q e o G n d v) :
    ∃ x y, BRmPast Q e o G n d x ∧ BRmEnd Q e o G n d y ∧ IntrinsicSum Q x y v := by
  obtain ⟨i,q,r,s,t,A,B,a,b,u,hi,iq,div,re,hs,st,old,_,first,_,Au,sA,tB,ab⟩ :=
    bk_interpolate w data hd nd hn hit
  have ht := rc_succ div.2.1 re
  obtain ⟨x,dA,_⟩ := am_total w (cd_axis w hd) A
  obtain ⟨y,tu,_⟩ := am_total w (cd_axis w ht) u
  obtain ⟨l,tA,_⟩ := am_total w (cd_axis w ht) A
  have ax := ad_right w (an_group w) st sA tA dA
  have lb := ag_distrib w Au tA tu tB
  refine ⟨x,y,⟨i,q,r,A,hi,iq,div,old,dA⟩,⟨q,r,t,u,div,re,first,tu⟩,?_⟩
  exact an_swap w (az_rotate w (an_swap w lb) (an_swap w ax) (an_swap w ab))

/-- The weights, last first sum and preceding double total all agree
    for any two readings of the same spacing. -/
theorem brm_data (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hn : rc_count Q e o n) :
    BOData Q e o (BRmPast Q e o G n) ∧ BOData Q e o (BRmEnd Q e o G n) := by
  have src := bk_at_data w data hn
  have sums := bo_sum_data w data
  constructor
  · refine ⟨?_,?_,?_⟩
    · intro d hd nd
      obtain ⟨v,hit⟩ := src.1 d hd nd
      obtain ⟨x,_,prev,_⟩ := brm_parts w data hn hd nd hit
      exact ⟨x,prev⟩
    · rintro d x hd _ ⟨i,_,_,a,_,_,_,old,da⟩
      exact whole_mul w (.inl hd) (bo_signed w sums old) da
    rintro d l x y hd _ dl ⟨i,q,r,a,hi,iq,div,old,da⟩ ⟨j,p,s,b,hj,jp,alt,prev,lb⟩
    have qp := (residue_unique w hd div (bx_division_move w alt (am_rev dl))).1
    have ij : SameRow Q i j := by
      rcases iq with ⟨io,qo⟩|ie
      · have jo := (jp.resolve_right (fun je => roc_live w hj je (am_trans (am_rev qp) qo))).1
        exact am_trans io (am_rev jo)
      exact rc_injective w ie (jp.resolve_left (fun h => roc_live w hi ie (am_trans qp h.2))) qp
    exact am_congr w da lb dl (bo_prefix w am_refl
      (fun u v a b hu nu _ => sums.2.2 u v a b hu nu) old prev ij)
  refine ⟨?_,?_,?_⟩
  · intro d hd nd
    obtain ⟨v,hit⟩ := src.1 d hd nd
    obtain ⟨_,y,_,last,_⟩ := brm_parts w data hn hd nd hit
    exact ⟨y,last⟩
  · rintro _ _ _ _ ⟨_,_,_,_,div,re,read,tu⟩
    exact whole_mul w (.inl (rc_succ div.2.1 re)) (bo_signed w data read) tu
  rintro d l x y hd _ dl ⟨q,r,t,a,div,re,hit,ta⟩ ⟨p,s,k,b,alt,se,read,kb⟩
  obtain ⟨qp,rs⟩ := residue_unique w hd div (bx_division_move w alt (am_rev dl))
  exact am_congr w ta kb ((an_group w).single ((ag_rows w rs am_refl am_refl).mp re) se)
    (bo_prefix w am_refl (fun u v a b hu nu _ => data.2.2 u v a b hu nu) hit read qp)

#print axioms BRmPast
#print axioms BRmEnd
#print axioms brm_parts
#print axioms brm_data
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
