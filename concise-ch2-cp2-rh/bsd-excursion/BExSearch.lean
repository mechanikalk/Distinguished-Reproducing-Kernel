import BExCharge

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

/-- A single signed square comparison strictly after c. -/
def BExAbove (Q : X → X → Prop) (e o : X) (G : X → X → Prop) (j c : X) : Prop :=
  ∃ n v x s z, rc_count Q e o n ∧ ¬ SameRow Q n o ∧ Smaller Q e o c n ∧
    BOTotal Q e o G n v ∧ am_mul Q e o j v x ∧ am_mul Q e o n n s ∧
    IntrinsicSum Q x s z ∧ Within Q e o o z

/-- At each position look for a signed square comparison, charging
    only the first c positions. Later positions that fail contribute
    at most zero to the harmonic sum plus six times the signed mass. -/
theorem bex_search (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hj : Whole Q e o j) (hc : rc_count Q e o c)
    (two : IntrinsicSum Q e e p) (four : IntrinsicSum Q p p q) (six : IntrinsicSum Q q p a)
    (hE : rc_count Q e o E)
    (early : ∀ i y t b x z, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o i c →
      rc_count Q e o y → am_mul Q e o i y l → BCnPart Q e o G l i t →
      am_mul Q e o j t b → am_mul Q e o a b x → IntrinsicSum Q y x z → Within Q e o z E)
    (rows : BOData Q e o F)
    (rule : ∀ i y, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o i r →
      F i y → rc_count Q e o y ∧ am_mul Q e o i y l)
    (mass : BOScan Q e o (BCnPart Q e o G l) o r v)
    (scan : BOScan Q e o F o r s) (jv : am_mul Q e o j v x)
    (ax : am_mul Q e o a x y) (sy : IntrinsicSum Q s y z) :
    BExAbove Q e o G j c ∨
      ∃ i t, rc_count Q e o i ∧ Within Q e o i r ∧ Within Q e o i c ∧
        am_mul Q e o i E t ∧ Within Q e o z t := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  have hp := rc_succ (count_one w) two
  have ha := count_add w (count_add w hp hp four) hp six
  have aj := am_star_axis w (whole_real w hj)
  refine mass (fun n u => ∀ s x y z, Within Q e o n r → BOScan Q e o F o n s →
    am_mul Q e o j u x → am_mul Q e o a x y → IntrinsicSum Q s y z →
    BExAbove Q e o G j c ∨
      ∃ i t, rc_count Q e o i ∧ Within Q e o i n ∧ Within Q e o i c ∧
        am_mul Q e o i E t ∧ Within Q e o z t) ?_ ?_ s x y z (bo_inside w) scan jv ax sy
  · intro n u no uo s x y z _ old ju ax sy
    have yo := (am_zero w ax).mpr (.inr ((am_zero w ju).mpr (.inr uo)))
    have zo := am_trans (am_rev ((rc_add_zero w yo).mp sy)) (bk_empty w no old)
    exact .inr ⟨o,o,rc_null am_refl,⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev no)⟩,
      ⟨c,hc,(zero c).1⟩,am_zero_left,⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr zo⟩⟩
  intro n m u v hn ih step add s x y z mr new jv ax sy
  have hm := rc_succ hn step
  have nm := roc_live w hn step
  have le : Within Q e o n m := ⟨e,count_one w,step⟩
  obtain ⟨_,t,part,ut⟩ := add.resolve_right (fun no => no.1 (cd_zero w hm am_refl))
  obtain ⟨S,old⟩ := bo_exists w rows (rc_null am_refl) hn
  obtain ⟨X,ju,_⟩ := am_total w aj u
  obtain ⟨Y,aX,_⟩ := am_total w (cd_axis w ha) X
  obtain ⟨Z,SY⟩ := plus S Y
  rcases ih S X Y Z (within_trans w le mr) old ju aX SY with hit|⟨i,b,hi,inn,ic,iE,Zb⟩
  · exact .inl hit
  obtain ⟨d,md⟩ := rows.1 m hm nm
  obtain ⟨hd,ml⟩ := rule m d hm nm mr md
  have Sd := bk_next w rows hn step old md new
  obtain ⟨T,jt,_⟩ := am_total w aj t
  obtain ⟨A,aT,_⟩ := am_total w (cd_axis w ha) T
  obtain ⟨D,dA⟩ := plus d A
  have ZD := bp_grid w Sd (ag_distrib w (ag_distrib w ut ju jt jv) aX aT ax) sy SY dA
  rcases bds_bound w (.inl hm) hc with cm|mc
  · obtain ⟨V,total⟩ := (bo_sum_data w (bo_sum_data w data)).1 m hm nm
    obtain ⟨J,jV,_⟩ := am_total w aj V
    obtain ⟨L,hL,mm⟩ := cd_mul w hm hm
    obtain ⟨P,JL⟩ := plus J L
    rcases whole_add w (whole_mul w hj (bo_signed w (bo_sum_data w data) total) jV) (.inl hL) JL
        with hP|⟨g,hg,gP⟩
    · exact .inl ⟨m,V,J,L,P,hm,nm,cm,total,jV,mm,JL,P,hP,(zero P).1⟩
    have low := bex_charge w hm nm two four six hd ml part data total jV mm JL
      ⟨g,hg,an_swap w gP⟩ jt aT dA
    exact .inr ⟨i,b,hi,within_trans w inn le,ic,iE,bds_harmonic_add w Zb low ZD (zero b).2⟩
  obtain ⟨k,ik⟩ := plus i e
  obtain ⟨B,_,kE⟩ := cd_mul w (rc_succ hi ik) hE
  have km := bds_harmonic_add w inn (bo_inside w) ik step
  exact .inr ⟨k,B,rc_succ hi ik,km,within_trans w km mc,kE,
    bds_harmonic_add w Zb (early m d t T A D hm nm mc hd ml part jt aT dA)
      ZD (ad_right w grp ik iE am_one_left kE)⟩

#print axioms BExAbove
#print axioms bex_search
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
