import BYnSide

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

/-- Lower the left multiplier without changing the cap, endpoint or total. -/
theorem byo_less (w : rw_marked Q e o f M D P)
    (hj : rc_count Q e o j) (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o)
    (hr : rc_count Q e o r) (hn : rc_count Q e o n) (hu : Whole Q e o u)
    (jk : Within Q e o j k) (bound : BEBox Q e o k r n u) : BEBox Q e o j r n u := by
  obtain ⟨v,_,kj⟩ := cd_mul w hk hj
  obtain ⟨s,_,jr⟩ := cd_mul w hj hr
  obtain ⟨t,_,kr⟩ := cd_mul w hk hr
  have le := be_mono w hr jk (aq_comm w jr (cd_axis w hr)) (aq_comm w kr (cd_axis w hr))
  exact be_reduce w hk nk hj hr hn hu kj kr
    (be_more w hn le (be_extend w hj (aq_comm w kj (cd_axis w hj)) jr bound))

/-- The complementary losses t and d jointly give p |u| ≤ 8 n².
    Both boxes concern the identical signed change δ at the identical N. -/
theorem byo_bound (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (hn : rc_count Q e o n) (hu : Whole Q e o u)
    (ht : rc_count Q e o t) (hd : rc_count Q e o d)
    (pp : am_mul Q e o p p m) (mz : IntrinsicSum Q m e z) (td : IntrinsicSum Q t d z)
    (two : IntrinsicSum Q e e i) (four : IntrinsicSum Q i i j) (eight : IntrinsicSum Q j j k)
    (pc : IntrinsicSum Q p p q) (qb : am_mul Q e o q n b)
    (hN : rc_count Q e o N) (Nb : Within Q e o N b) (pu : am_mul Q e o p u δ)
    (left : BEBox Q e o t e N δ) (right : BEBox Q e o d e N δ) :
    BEBox Q e o p k n u := by
  have grp := an_group w
  have hi := rc_succ (count_one w) two
  have hj := count_add w hi hi four
  have hk := count_add w hj hj eight
  have hm := count_mul w hp hp pp
  have hz := rc_succ hm mz
  have hb := count_mul w (count_add w hp hp pc) hn qb
  obtain ⟨a,ha,pn⟩ := cd_mul w hp hn
  have ab := ad_right w grp pc pn pn qb
  obtain ⟨c,_,aa⟩ := cd_mul w ha ha
  obtain ⟨r,_,ba⟩ := cd_mul w hb ha
  obtain ⟨y,_,bb⟩ := cd_mul w hb hb
  have ic := (ri_double w two).mpr (ad_right w grp ab aa aa ba)
  obtain ⟨v,jc,_⟩ := am_total w (cd_axis w hj) c
  have jy := am_move w jc am_refl am_refl
    (grp.single (ad_right w grp four ic ic jc) (ag_distrib w ab ba ba bb))
  obtain ⟨g,kg,_⟩ := am_total w (cd_axis w hk) c
  have yy := ad_right w grp eight jy jy kg
  obtain ⟨l,hl,nn⟩ := cd_mul w hn hn
  obtain ⟨s,hs,kl⟩ := cd_mul w hk hl
  have mg := packet_commute w kl (aq_quad w pn pn pp nn aa) kg
  obtain ⟨R,_,zs⟩ := cd_mul w hz hs
  have gR := be_mono w hs ⟨e,count_one w,mz⟩
    (aq_comm w mg (cd_axis w hs)) (aq_comm w zs (cd_axis w hs))
  obtain ⟨x,_,NN⟩ := cd_mul w hN hN
  have xy := be_both w hN hb Nb NN bb
  obtain ⟨α,tu,_⟩ := am_total w (cd_axis w ht) δ
  obtain ⟨β,du,_⟩ := am_total w (cd_axis w hd) δ
  obtain ⟨γ,zu,_⟩ := am_total w (cd_axis w hz) δ
  have both := be_plus w (be_extent w xy (be_read w left tu NN am_one_left))
    (be_extent w xy (be_read w right du NN am_one_left)) (ad_right w grp td tu du zu) yy
  exact ⟨δ,l,s,pu,nn,kl,be_drop w hz (roc_live w hm mz) hs
    (whole_mul w (.inl hp) hu pu) zu zs (be_extent w gR both)⟩

#print axioms byo_less
#print axioms byo_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
