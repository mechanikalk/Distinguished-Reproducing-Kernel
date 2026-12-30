import BMdDouble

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

/-- All comparisons concern the same signed scan. -/
theorem bmd_pay (w : rw_marked Q e o f M D P)
    (hg : rc_count Q e o g) (ng : ¬ SameRow Q g o)
    (two : IntrinsicSum Q e e p) (gp : am_mul Q e o g p t)
    (loss : BClLoss Q e o G m a x c)
    (ga : am_mul Q e o g a h) (rh : Within Q e o r h)
    (small : ∀ s y, BOTotal Q e o G m s → am_mul Q e o t s y → Box Q e o y r) :
    ∃ u v, am_mul Q e o t c u ∧ am_mul Q e o p c v ∧
      Within Q e o r u ∧ Within Q e o a v := by
  obtain ⟨_,⟨hx,s,read,sgn⟩,hc,xc⟩ := loss
  have ha := count_add w hx hc xc
  have ht := count_mul w hg (rc_succ (count_one w) two) gp
  obtain ⟨y,ty,_⟩ := am_total w (cd_axis w ht) s
  obtain ⟨d,xx⟩ := (an_group w).reversible.toProbeSum.total x x
  obtain ⟨z,_,gd⟩ := cd_mul w hg (count_add w hx hx xx)
  have tx := am_compose w gp ((ri_double w two).mpr xx) gd
  have zr : Within Q e o z r := by
    rcases sgn with eq|neg
    · exact bk_upper w (bo_box w (am_congr w ty tx am_refl eq) (small s y read ty))
    exact bk_upper w (be_neg w
      (ag_distrib w (an_swap w neg) ty tx (am_zero_right w (cd_axis w ht))) (small s y read ty))
  have da := be_order w hg ng (count_add w hx hx xx) ha gd ga (within_trans w zr rh)
  have le := be_skip w xx (an_swap w xc) da
  obtain ⟨v,cc⟩ := (an_group w).reversible.toProbeSum.total c c
  have av := bds_harmonic_add w le (bo_inside w) xc cc
  obtain ⟨u,_,gv⟩ := cd_mul w hg (count_add w hc hc cc)
  have pc := (ri_double w two).mpr cc
  exact ⟨u,v,am_compose w gp pc gv,pc,within_trans w rh (be_mono w hg av ga gv),av⟩

/-- A thin signed reading has arbitrarily late quadratic loss.
    The scale is eight times the first-scan scale. -/
theorem bmd_thin (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o)
    (two : IntrinsicSum Q e e p) (four : am_mul Q e o p p q)
    (qk : am_mul Q e o q k g) (gp : am_mul Q e o g p t)
    (peaks : BMdPeaks Q e o G k) (thin : BOThin Q e o G) :
    BClOften Q e o G t p := by
  have hp := rc_succ (count_one w) two
  have np := ri_two_live w two
  have hg := count_mul w (count_mul w hp hp four) hk qk
  have ng := aq_live w qk (aq_live w four np np) nk
  obtain ⟨a,ha,late⟩ := thin t (count_mul w hg hp gp) (aq_live w gp ng np)
  intro b hb
  obtain ⟨l,hl,join⟩ := bb_middle_after w ha hb
  obtain ⟨n,u,v,hn,nn,ln,first,ku,nv⟩ := peaks l hl
  obtain ⟨m,nm⟩ := (an_group w).reversible.toProbeSum.total n n
  have hm := count_add w hn hn nm
  have live := aq_live w ((ri_double w two).mpr nm) np nn
  obtain ⟨am',bm,_⟩ := join m (within_trans w ln ⟨n,hn,nm⟩)
  obtain ⟨y,x,c,loss⟩ := bcl_exact w data hm live
  obtain ⟨r,h,sq,gy,rh⟩ := bmd_double w data hk two four qk hn first ku nv nm loss.1
  obtain ⟨i,j,tc,pc,ri,yj⟩ := bmd_pay w hg ng two gp loss gy rh
    (fun s z read tz => late m s z r hm live am' read tz sq)
  exact ⟨m,y,x,c,r,i,j,hm,live,bm,loss,sq,tc,pc,ri,yj⟩

#print axioms bmd_pay
#print axioms bmd_thin
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
