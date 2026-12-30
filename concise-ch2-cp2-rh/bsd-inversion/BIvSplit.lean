import BCrReturn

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

/-- Split a scan at a divisibility test. The two sums together use
    each price exactly once, even when several prime directions meet. -/
def BIvPart (Q : X → X → Prop) (o : X) (C : X → Prop)
    (R : X → X → Prop) (i y : X) : Prop :=
  (C i ∧ R i y) ∨ (¬ C i ∧ SameRow Q y o)

theorem biv_split (w : rw_marked Q e o f M D P) (hr : rc_count Q e o r)
    (scan : BOScan Q e o R o n s) :
    ∃ a b, BOScan Q e o (BIvPart Q o (fun i => ¬ CountDvd Q e o r i) R) o n a ∧
      BOScan Q e o (BIvPart Q o (CountDvd Q e o r) R) o n b ∧ IntrinsicSum Q a b s := by
  let L := BIvPart Q o (fun i => ¬ CountDvd Q e o r i) R
  let H := BIvPart Q o (CountDvd Q e o r) R
  have grp := an_group w
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  refine scan (fun j t => ∃ a b, BOScan Q e o L o j a ∧ BOScan Q e o H o j b ∧
    IntrinsicSum Q a b t) ?_ ?_
  · intro j t jo to'
    exact ⟨o,t,bo_start jo am_refl,bo_start jo to',(zero t).1⟩
  rintro i j u v hi ⟨a,b,left,right,ab⟩ ij add
  have hj := rc_succ hi ij
  have jo := cd_zero w hj (show SameRow Q o o from am_refl)
  obtain ⟨_,x,jx,ux⟩ := add.resolve_right (fun no => no.1 jo)
  rcases cd_decide w hr hj with yes|no
  · obtain ⟨z,bx⟩ := grp.reversible.toProbeSum.total b x
    exact ⟨a,z,bo_next hi left ij (.inl ⟨jo,o,.inr ⟨fun miss => miss yes,am_refl⟩,(zero a).2⟩),
      bo_next hi right ij (.inl ⟨jo,x,.inl ⟨yes,jx⟩,bx⟩),az_rotate w ab bx ux⟩
  obtain ⟨z,ax⟩ := grp.reversible.toProbeSum.total a x
  exact ⟨z,b,bo_next hi left ij (.inl ⟨jo,x,.inl ⟨no,jx⟩,ax⟩),
    bo_next hi right ij (.inl ⟨jo,o,.inr ⟨no,am_refl⟩,(zero b).2⟩),
    an_swap w (az_rotate w (an_swap w ab) ax ux)⟩

/-- On the positive scan every visited price is at most the total. -/
theorem biv_seen (w : rw_marked Q e o f M D P) (scan : BOScan Q e o R o n s)
    (pos : ∀ i y, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o i n →
      R i y → rc_count Q e o y) :
    rc_count Q e o s ∧ ∀ d, rc_count Q e o d → ¬ SameRow Q d o → Within Q e o d n →
      ∃ i y, rc_count Q e o i ∧ ¬ SameRow Q i o ∧ SameRow Q d i ∧
        R i y ∧ Within Q e o y s := by
  refine scan (fun j z => Within Q e o j n → rc_count Q e o z ∧
    ∀ d, rc_count Q e o d → ¬ SameRow Q d o → Within Q e o d j →
      ∃ i y, rc_count Q e o i ∧ ¬ SameRow Q i o ∧ SameRow Q d i ∧
        R i y ∧ Within Q e o y z) ?_ ?_ (bo_inside w)
  · intro j z jo zo _
    refine ⟨rc_null zo,?_⟩
    rintro d hd nd ⟨g,hg,dg⟩
    exact (nd (ro_proper w (roc_nonnegative w hd) (roc_nonnegative w hg)
      ((ag_rows w am_refl am_refl jo).mp dg)).1).elim
  intro i j u v hi ih ij add jn
  have hj := rc_succ hi ij
  have nj := roc_live w hi ij
  obtain ⟨hu,prior⟩ := ih (within_trans w ⟨e,count_one w,ij⟩ jn)
  obtain ⟨_,x,jx,ux⟩ := add.resolve_right (fun no => no.1 (cd_zero w hj am_refl))
  have hx := pos j x hj nj jn jx
  refine ⟨count_add w hu hx ux,?_⟩
  intro d hd nd dj
  rcases hs_row_cases w d j with eq|ne
  · exact ⟨j,x,hj,nj,eq,jx,⟨u,hu,an_swap w ux⟩⟩
  obtain ⟨t,y,ht,nt,dt,ty,yu⟩ := prior d hd nd (bqh_back w ij dj ne)
  exact ⟨t,y,ht,nt,dt,ty,within_trans w yu ⟨x,hx,ux⟩⟩

#print axioms BIvPart
#print axioms biv_split
#print axioms biv_seen
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
