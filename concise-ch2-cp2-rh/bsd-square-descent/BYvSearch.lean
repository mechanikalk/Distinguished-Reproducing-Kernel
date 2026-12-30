import BYuModel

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
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

def BYvAbove (Q : X → X → Prop) (e o : X) (G : X → X → Prop) (j c N : X) : Prop :=
  ∃ n v x s z, rc_count Q e o n ∧ ¬ SameRow Q n o ∧ Smaller Q e o c n ∧ Within Q e o n N ∧
    BOTotal Q e o G n v ∧ am_mul Q e o j v x ∧ am_mul Q e o n n s ∧
    IntrinsicSum Q x s z ∧ Within Q e o o z

/-- Retain both cutoffs. Unless the signed square comparison succeeds
    in (c,r], the harmonic sum plus six times the signed mass at r
    is bounded above by its own value somewhere at or before c. -/
theorem byv_search (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hj : Whole Q e o j) (hc : rc_count Q e o c)
    (two : IntrinsicSum Q e e p) (four : IntrinsicSum Q p p q) (six : IntrinsicSum Q q p a)
    (rows : BOData Q e o F)
    (rule : ∀ i y, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o i r →
      F i y → rc_count Q e o y ∧ am_mul Q e o i y l)
    (mass : BOScan Q e o (BCnPart Q e o G l) o r v)
    (scan : BOScan Q e o F o r s) (jv : am_mul Q e o j v x)
    (ax : am_mul Q e o a x y) (sy : IntrinsicSum Q s y z) :
    BYvAbove Q e o G j c r ∨
      ∃ i b d k A B, rc_count Q e o i ∧ Within Q e o i c ∧
      BOScan Q e o F o i b ∧ BOScan Q e o (BCnPart Q e o G l) o i d ∧
      am_mul Q e o j d k ∧ am_mul Q e o a k A ∧ IntrinsicSum Q b A B ∧ Within Q e o z B := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  have hp := rc_succ (count_one w) two
  have ha := count_add w (count_add w hp hp four) hp six
  have aj := am_star_axis w (whole_real w hj)
  refine (mass (fun n u => BOScan Q e o (BCnPart Q e o G l) o n u ∧
    ∀ s x y z, Within Q e o n r → BOScan Q e o F o n s →
    am_mul Q e o j u x → am_mul Q e o a x y → IntrinsicSum Q s y z →
    BYvAbove Q e o G j c r ∨
      ∃ i b d k A B, rc_count Q e o i ∧ Within Q e o i c ∧
      BOScan Q e o F o i b ∧ BOScan Q e o (BCnPart Q e o G l) o i d ∧
      am_mul Q e o j d k ∧ am_mul Q e o a k A ∧ IntrinsicSum Q b A B ∧ Within Q e o z B) ?_ ?_).2 s x y z (bo_inside w) scan jv ax sy
  · intro n u no uo
    have here : BOScan Q e o (BCnPart Q e o G l) o n u := bo_start no uo
    refine ⟨here,?_⟩
    intro s x y z _ old ju ax sy
    exact .inr ⟨n,s,u,x,y,z,rc_null no,⟨c,hc,(ag_rows w (am_rev no) am_refl am_refl).mp
      (zero c).1⟩,old,here,ju,ax,sy,bo_inside w⟩
  intro n m u v hn ih step add
  have here := bo_next hn ih.1 step add
  refine ⟨here,?_⟩
  intro s x y z mr new jv ax sy
  have cm := (bds_bound w (.inl (rc_succ hn step)) hc)
  rcases cm with cm|mc
  case inr => exact .inr ⟨m,s,v,x,y,z,rc_succ hn step,mc,new,here,jv,ax,sy,bo_inside w⟩
  have hm := rc_succ hn step
  have nm := roc_live w hn step
  have le : Within Q e o n m := ⟨e,count_one w,step⟩
  obtain ⟨_,t,part,ut⟩ := add.resolve_right (fun no => no.1 (cd_zero w hm am_refl))
  obtain ⟨S,old⟩ := bo_exists w rows (rc_null am_refl) hn
  obtain ⟨X,ju,_⟩ := am_total w aj u
  obtain ⟨Y,aX,_⟩ := am_total w (cd_axis w ha) X
  obtain ⟨Z,SY⟩ := plus S Y
  rcases ih.2 S X Y Z (within_trans w le mr) old ju aX SY with hit|⟨i,b,h,k,C,E,hi,ic,ib,ihit,jh,ak,bc,ZE⟩
  · exact .inl hit
  obtain ⟨d,md⟩ := rows.1 m hm nm
  obtain ⟨hd,ml⟩ := rule m d hm nm mr md
  have Sd := bk_next w rows hn step old md new
  obtain ⟨T,jt,_⟩ := am_total w aj t
  obtain ⟨A,aT,_⟩ := am_total w (cd_axis w ha) T
  obtain ⟨D,dA⟩ := plus d A
  have ZD := bp_grid w Sd (ag_distrib w (ag_distrib w ut ju jt jv) aX aT ax) sy SY dA
  obtain ⟨V,total⟩ := (bo_sum_data w (bo_sum_data w data)).1 m hm nm
  obtain ⟨J,jV,_⟩ := am_total w aj V
  obtain ⟨L,hL,mm⟩ := cd_mul w hm hm
  obtain ⟨P,JL⟩ := plus J L
  rcases whole_add w (whole_mul w hj (bo_signed w (bo_sum_data w data) total) jV) (.inl hL) JL
        with hP|⟨g,hg,gP⟩
  · exact .inl ⟨m,V,J,L,P,hm,nm,cm,mr,total,jV,mm,JL,P,hP,(zero P).1⟩
  have low := bex_charge w hm nm two four six hd ml part data total jV mm JL
      ⟨g,hg,an_swap w gP⟩ jt aT dA
  exact .inr ⟨i,b,h,k,C,E,hi,ic,ib,ihit,jh,ak,bc,bds_harmonic_add w ZE low ZD (zero E).2⟩

#print axioms BYvAbove
#print axioms byv_search
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
