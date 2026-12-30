import BWsUpper1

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

/-- Scan the weighted double totals against the harmonic row. Only
    indices through the initial cutoff can use a copy of E. -/
theorem bws_upper_scan (w : rw_marked Q e o f M D P)
    (hb : rc_count Q e o b) (hl : rc_count Q e o l) (hm : rc_count Q e o m)
    (hE : rc_count Q e o E) (cover : BACovers Q e o r l)
    (early : ∀ i t x, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o i b →
      BCnPart Q e o G l i t → am_mul Q e o m t x → Box Q e o x E)
    (late : ∀ i y t x, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o b i →
      rc_count Q e o y → am_mul Q e o i y l →
      BCnPart Q e o G l i t → am_mul Q e o m t x → Box Q e o x y)
    (mass : BOScan Q e o (BCnPart Q e o G l) o r v)
    (scan : BOScan Q e o (BNpPart Q e o (BAOnes Q e) l) o r s)
    (mv : am_mul Q e o m v x) :
    ∃ i p t, rc_count Q e o i ∧ Within Q e o i r ∧ Within Q e o i b ∧
      am_mul Q e o i E p ∧ IntrinsicSum Q s p t ∧ Box Q e o x t := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  have rows := bnp_part w (ba_ones w) hl
  refine mass (fun n u => ∀ s x, Within Q e o n r →
    BOScan Q e o (BNpPart Q e o (BAOnes Q e) l) o n s → am_mul Q e o m u x →
    ∃ i p t, rc_count Q e o i ∧ Within Q e o i n ∧ Within Q e o i b ∧
      am_mul Q e o i E p ∧ IntrinsicSum Q s p t ∧ Box Q e o x t)
    ?_ ?_ s x (bo_inside w) scan mv
  · intro n u no uo s x _ old mu
    exact ⟨o,o,o,rc_null am_refl,⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev no)⟩,
      ⟨b,hb,(zero b).1⟩,am_zero_left,(rc_add_zero w am_refl).mpr (bk_empty w no old),
      o,rc_null am_refl,bo_inside w,.inl ((am_zero w mu).mpr (.inr uo))⟩
  intro n j u v hn ih step add s x jr new mv
  have hj := rc_succ hn step
  have nj := roc_live w hn step
  have le : Within Q e o n j := ⟨e,count_one w,step⟩
  obtain ⟨_,a,part,ua⟩ := add.resolve_right (fun no => no.1 (cd_zero w hj am_refl))
  obtain ⟨S,old⟩ := bo_exists w rows (rc_null am_refl) hn
  obtain ⟨X,mu,_⟩ := am_total w (cd_axis w hm) u
  obtain ⟨i,p,t,hi,inn,ib,iE,Sp,box⟩ := ih S X (within_trans w le jr) old mu
  obtain ⟨d,jd⟩ := rows.1 j hj nj
  obtain ⟨hd,jl⟩ := bmag_ones w hl cover j d hj nj jr jd
  have Sd := bk_next w rows hn step old jd new
  obtain ⟨A,ma,_⟩ := am_total w (cd_axis w hm) a
  have XA := ag_distrib w ua mu ma mv
  rcases bds_bound w (.inl hj) hb with ⟨g,hg,_,bg⟩|jb
  · obtain ⟨T,td⟩ := plus t d
    exact ⟨i,p,T,hi,within_trans w inn le,ib,iE,bp_grid w Sp (zero d).2 td Sd (zero p).2,
      be_plus w box (late j d a A hj nj ⟨g,hg,bg⟩ hd jl part ma) XA td⟩
  obtain ⟨k,ik⟩ := plus i e
  obtain ⟨P,_,kE⟩ := cd_mul w (rc_succ hi ik) hE
  obtain ⟨D,dE⟩ := plus d E
  obtain ⟨T,tD⟩ := plus t D
  have kj := bds_harmonic_add w inn (bo_inside w) ik step
  have pE := ad_right w grp ik iE am_one_left kE
  exact ⟨k,P,T,rc_succ hi ik,kj,within_trans w kj jb,kE,bp_grid w Sp dE tD Sd pE,
    be_plus w box (be_extent w ⟨d,hd,an_swap w dE⟩ (early j a A hj nj jb part ma)) XA tD⟩

#print axioms bws_upper_scan
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
