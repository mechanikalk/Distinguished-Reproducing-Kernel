import BYwBudget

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

/-- The squared endpoint and the spacing s both constrain the same
    scan length n. Their product gives enough room for 24r(k+d). -/
theorem byw_average_length (w : rw_marked Q e o f M D P)
    (hh : rc_count Q e o h) (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o)
    (hn : rc_count Q e o n) (hr : rc_count Q e o r) (hd : rc_count Q e o d)
    (sn : am_mul Q e o s n u) (rr : am_mul Q e o r r u) (dd : am_mul Q e o d d r)
    (two : IntrinsicSum Q e e q) (forty : am_mul Q e o h q p)
    (kd : Within Q e o k d) (ds : ∃ y, am_mul Q e o p s y ∧ Within Q e o y d)
    (add : IntrinsicSum Q k d γ) (hY : am_mul Q e o h γ a)
    (ha : rc_count Q e o a) (ra : am_mul Q e o r a b) : Within Q e o b n := by
  obtain ⟨y,ps,yd⟩ := ds
  have hq := rc_succ (count_one w) two
  have hy := count_mul w (count_mul w hh hq forty) hs ps
  obtain ⟨t,ht,sh⟩ := cd_mul w hs hh
  obtain ⟨x,_,sa⟩ := cd_mul w hs ha
  obtain ⟨j,_,qd⟩ := cd_mul w hq hd
  obtain ⟨m,_,ym⟩ := cd_mul w hy hd
  obtain ⟨v,_,rx⟩ := cd_mul w hr (count_mul w hs ha sa)
  have gj := bds_harmonic_add w kd (bo_inside w) add ((ri_double w two).mp qd)
  have tq := am_compose w sh forty (aq_comm w ps (cd_axis w hs))
  have xm := be_mono w ht gj (am_compose w sh hY sa) (bhc_assoc w tq qd ym)
  have mr := be_mono w hd yd (aq_comm w ym (cd_axis w hd)) dd
  exact be_order w hs ns (count_mul w hr ha ra) hn (packet_commute w ra sa rx) sn
    (be_mono w hr (within_trans w xm mr) rx rr)

/-- Dividing the budget between the two contributions. Each can use
    at most one copy of Jln after multiplying the whole bound by eight. -/
theorem byw_average_end (w : rw_marked Q e o f M D P)
    (hJ : rc_count Q e o J) (nJ : ¬ SameRow Q J o) (hg : rc_count Q e o g)
    (hx : rc_count Q e o x) (hv : rc_count Q e o v) (two : IntrinsicSum Q e e q)
    (eight : am_mul Q e o q m g) (Jz : am_mul Q e o J z a) (mz : am_mul Q e o m z v)
    (Jx : am_mul Q e o J x b) (ad : IntrinsicSum Q A d c) (ac : Within Q e o a c)
    (gA : am_mul Q e o g A i) (ib : Within Q e o i b)
    (gd : am_mul Q e o g d j) (jb : Within Q e o j b) : Within Q e o v x := by
  have hq := rc_succ (count_one w) two
  obtain ⟨l,hl,Jv⟩ := cd_mul w hJ hv
  obtain ⟨u,_,ql⟩ := cd_mul w hq hl
  have hb := count_mul w hJ hx Jx
  obtain ⟨r,_,qb⟩ := cd_mul w hq hb
  obtain ⟨t,gc,_⟩ := am_total w (cd_axis w hg) c
  have ga := am_compose w eight (packet_commute w Jz mz Jv) ql
  have ur := within_trans w (be_mono w hg ac ga gc)
    (bds_harmonic_add w ib jb (ag_distrib w ad gA gd gc) ((ri_double w two).mp qb))
  exact be_order w hJ nJ hv hx Jv Jx (be_order w hq (ri_two_live w two) hl hb ql qb ur)

#print axioms byw_average_length
#print axioms byw_average_end
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
