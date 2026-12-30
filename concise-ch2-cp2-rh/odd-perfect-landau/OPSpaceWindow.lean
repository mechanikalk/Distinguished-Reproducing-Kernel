import OPSpaceFinish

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

/-- Fix the width before specifying how far out to look.
    H marks fit inside one interval. Their cofactors recur and are
    pairwise coprime, so any fewer than H nonunit rows miss one. -/
theorem op_space_window {H : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hH : rc_count Q e o H) :
    ∃ W, rc_count Q e o W ∧ (¬ SameRow Q W o) ∧ ∀ b, rc_count Q e o b →
    ∃ A C R V, rc_count Q e o A ∧ IntrinsicSum Q A W C ∧ OPRowProduct Q e o R H V ∧
      (∀ p, R p → ∃ q, OPNestEcho Q e o d b H p q ∧ OPSpaceAt Q e o d b A C p q) ∧
      (∀ p r q i, R p → R r → OPNestRead Q e o d b p q → OPNestRead Q e o d b r i →
        (¬ SameRow Q p r) → CountCoprime Q e o q i) ∧
      ∀ j, Smaller Q e o j H → OPNestAvoid Q e o d b R j := by
  have one := count_one w
  have hd := rc_succ one two
  have nd := roc_live w one two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  obtain ⟨s,hs,six⟩ := cd_mul w ht hd
  obtain ⟨u',hu',eighteen⟩ := cd_mul w hs ht
  obtain ⟨i,hi,eight⟩ := cd_mul w hl hd
  obtain ⟨j,hj,scale⟩ := cd_mul w hi hu'
  obtain ⟨J,hJ,double⟩ := cd_mul w hj hd
  obtain ⟨h,K,n,m,v,c,g,F,U,Y,T,he,hK,nK,_,hn,kn,hm,nm,jb,ve,
      hg,ng,dg,cover,batch,jx,xy,uy,_⟩ :=
    op_space_width w two three four six eighteen eight scale double (rc_null (o := o) am_refl) hH
  have hF := count_mul w hd hg dg
  have nf := aq_live w dg nd ng
  have df : CountDvd Q e o d F := ⟨g,hg,dg⟩
  have gf : CountDvd Q e o g F := ⟨d,hd,aq_comm w dg (cd_axis w hg)⟩
  have mc : Within Q e o m c := within_trans w ⟨o,rc_null am_refl,jb⟩ ⟨e,one,ve⟩
  have stride : ∀ a, rc_count Q e o a → (¬ SameRow Q a o) → Within Q e o a m → CountDvd Q e o a F :=
    fun a ha na am => cd_trans w (cover a ha na (within_trans w am mc)) gf
  have hn' := count_mul w (rc_succ hH he) hK hn
  have nn := aq_live w hn (roc_live w hH he) nK
  obtain ⟨W,Z,fm,hZ,_,scan⟩ :=
    op_nest_fan w two three four six eighteen eight scale double kn hg ng dg hn' nn
  have hW := count_mul w hF hm fm
  have nW := aq_live w fm nf nm
  refine ⟨W,hW,nW,?_⟩
  intro b hb
  obtain ⟨a,ha,bb⟩ := cd_mul w hb hb
  obtain ⟨B,be⟩ := (an_group w).reversible.toProbeSum.total a e
  have hB := rc_succ ha be
  obtain ⟨L,zB⟩ := (an_group w).reversible.toProbeSum.total Z B
  have hL := count_add w hZ hB zB
  have nL : ¬ SameRow Q L o := fun h => roc_live w ha be (ro_proper w (roc_nonnegative w hZ)
    (roc_nonnegative w hB) ((ag_rows w am_refl am_refl h).mp zB)).2
  obtain ⟨r,hr,nL'⟩ := cd_mul w hn' hL
  obtain ⟨k,hk,jr⟩ := cd_mul w hJ hr
  obtain ⟨u,hu,fk⟩ := cd_mul w hF hk
  obtain ⟨s,_,wu⟩ := cd_mul w hW hu
  obtain ⟨l',S,V,_,prod,all⟩ := scan L r k u s hL ⟨B,hB,zB⟩ nL' jr fk wu
  have wl := am_compose w fm (am_compose w kn nL' jr) fk
  have nu := aq_live w wl nW nL
  have uv := divisor_within w hu (aq_live w wu nW nu) ⟨W,hW,aq_comm w wu (cd_axis w hu)⟩
  have lu := divisor_within w hL nu ⟨W,hW,aq_comm w wl (cd_axis w hL)⟩
  have le := within_trans w ⟨Z,hZ,an_swap w zB⟩ (within_trans w lu uv)
  exact op_space_finish w two hg dg hF nf df fk uv stride fm batch hm hH hK nK he hn jx xy uy
    hb bb be le prod all

#print axioms op_space_window
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
