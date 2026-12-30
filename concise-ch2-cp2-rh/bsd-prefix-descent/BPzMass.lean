import BPzGap
import BPzQuarter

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
variable {E₀ : X → Prop}

/-- Sum the prefix magnitudes using the same drops as the signed scan. -/
def BPzWeight (Q : X → X → Prop) (e o : X) (G : X → X → Prop) (n l i g : X) : Prop :=
  BOScan Q e o (fun d y => ∃ r s, BSpGap Q e o n d r ∧
    BSmSize Q e o (BOScan Q e o (BSpSlice Q e o G l) o) d s ∧
    am_mul Q e o r s y) o i g

/-- Split the sum of prefix magnitudes at a. Once d passes a,
    its drop covers at least half the endpoint. Thus twice the
    weighted sum covers n times the entire remaining mass. -/
theorem bpz_mass (w : rw_marked Q e o f M D P) (hn : rc_count Q e o n)
    (ha : rc_count Q e o a)
    (last : ∀ d r x y q, rc_count Q e o d → Smaller Q e o a d → rc_count Q e o r →
      IntrinsicSum Q d d x → IntrinsicSum Q n r y → Within Q e o x y →
      IntrinsicSum Q r r q → Within Q e o n q)
    (mix : BSpMix Q e o G n l i t z) :
    ∃ j h c u g x r m, rc_count Q e o j ∧ Within Q e o j a ∧
      rc_count Q e o h ∧ rc_count Q e o c ∧ IntrinsicSum Q h c u ∧
      BOScan Q e o (BSmSize Q e o (BOScan Q e o (BSpSlice Q e o G l) o)) o j h ∧
      BOScan Q e o (BSmSize Q e o (BOScan Q e o (BSpSlice Q e o G l) o)) o i u ∧
      BPzWeight Q e o G n l i g ∧ rc_count Q e o g ∧ am_mul Q e o n c x ∧
      IntrinsicSum Q g g r ∧ Within Q e o x r ∧ am_mul Q e o n u m ∧
      Within Q e o g m ∧ Box Q e o z g := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have ho : rc_count Q e o o := rc_null am_refl
  have no := am_zero_right w (cd_axis w hn)
  have oo : IntrinsicSum Q o o o := (rc_add_zero w am_refl).mpr am_refl
  refine mix (fun i _ z =>
    ∃ j h c u g x r m, rc_count Q e o j ∧ Within Q e o j a ∧
      rc_count Q e o h ∧ rc_count Q e o c ∧ IntrinsicSum Q h c u ∧
      BOScan Q e o (BSmSize Q e o (BOScan Q e o (BSpSlice Q e o G l) o)) o j h ∧
      BOScan Q e o (BSmSize Q e o (BOScan Q e o (BSpSlice Q e o G l) o)) o i u ∧
      BPzWeight Q e o G n l i g ∧ rc_count Q e o g ∧ am_mul Q e o n c x ∧
      IntrinsicSum Q g g r ∧ Within Q e o x r ∧ am_mul Q e o n u m ∧
      Within Q e o g m ∧ Box Q e o z g) ?_ ?_
  · intro i _ z io _ zo
    exact ⟨o,o,o,o,o,o,o,o,ho,⟨a,ha,an_swap w ((rc_add_zero w am_refl).mpr am_refl)⟩,
      ho,ho,oo,bo_start am_refl am_refl,bo_start io am_refl,bo_start io am_refl,
      ho,no,oo,bo_inside w,no,bo_inside w,o,ho,bo_inside w,.inl zo⟩
  rintro i d _ z s r v _ y hi ⟨j,h,c,u,g,x,t,m,hj,ja,hh,hc,hu,headScan,fullScan,
    weighted,hg,nc,gg,xt,nu,gm,box⟩ id' dn scan hs gap hr rn rv _ zv
  have hd := rc_succ hi id'
  have nd := roc_live w hi id'
  have hit := cd_zero w hd (show SameRow Q o o from am_refl)
  obtain ⟨b,hb,sign⟩ : ∃ b, rc_count Q e o b ∧ (SameRow Q s b ∨ IntrinsicSum Q b s o) := by
    rcases hs with pos|⟨b,hb,bs⟩
    · exact ⟨s,pos,.inl am_refl⟩
    exact ⟨b,hb,.inr bs⟩
  have atD : BSmSize Q e o (BOScan Q e o (BSpSlice Q e o G l) o) d b :=
    ⟨hb,s,scan,sign⟩
  obtain ⟨p,hp,rb⟩ := cd_mul w hr hb
  obtain ⟨q,ub⟩ := plus u b
  obtain ⟨k,gp⟩ := plus g p
  have hk := count_add w hg hp gp
  have hq := count_add w (count_add w hh hc hu) hb ub
  have full' := bo_next hi fullScan id' (.inl ⟨hit,b,atD,ub⟩)
  have wgt : BPzWeight Q e o G n l d k :=
    bo_next hi weighted id' (.inl ⟨hit,p,⟨r,b,gap,atD,rb⟩,gp⟩)
  have bound : Box Q e o v p := bq_box_mul w (be_self w hr) ⟨b,hb,bo_inside w,sign⟩ rv rb
  have sm := be_plus w box bound zv gp
  obtain ⟨B,_,nb⟩ := cd_mul w hn hb
  obtain ⟨m',_,nq⟩ := cd_mul w hn hq
  have pB := be_mono w hb rn (aq_comm w rb (cd_axis w hb)) (aq_comm w nb (cd_axis w hb))
  have km := bds_harmonic_add w gm pB gp (ag_distrib w ub nu nb nq)
  obtain ⟨R',kk⟩ := plus k k
  rcases bsp_compare w hd (.inl ha) with da|ad
  · exact ⟨d,q,o,q,k,o,R',m',hd,da,hq,ho,(rc_add_zero w am_refl).mpr am_refl,
      full',full',wgt,hk,no,kk,
      ⟨R',count_add w hk hk kk,an_swap w ((rc_add_zero w am_refl).mpr am_refl)⟩,nq,km,sm⟩
  obtain ⟨c',cb⟩ := plus c b
  have hc' := count_add w hc hb cb
  obtain ⟨x',_,nc'⟩ := cd_mul w hn hc'
  obtain ⟨d',dd⟩ := plus d d
  obtain ⟨n',nr⟩ := plus n r
  obtain ⟨r',rr⟩ := plus r r
  have high := last d r d' n' r' hd ad hr dd nr (bpz_gap w hn hd nd dn gap dd nr) rr
  obtain ⟨p',_,rb'⟩ := cd_mul w (count_add w hr hr rr) hb
  have pp := ad_right w grp rr rb rb rb'
  have cover := be_mono w hb high (aq_comm w nb (cd_axis w hb)) (aq_comm w rb' (cd_axis w hb))
  have top := bds_harmonic_add w xt cover (ag_distrib w cb nc nb nc') (bp_grid w gp gp kk gg pp)
  exact ⟨j,h,c',q,k,x',R',m',hj,ja,hh,hc',az_rotate w hu cb ub,headScan,full',
    wgt,hk,nc',kk,top,nq,km,sm⟩

#print axioms BPzWeight
#print axioms bpz_mass
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
