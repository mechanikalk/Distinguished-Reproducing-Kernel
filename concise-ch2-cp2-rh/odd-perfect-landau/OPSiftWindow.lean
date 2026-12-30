import OPSiftPack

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

/-- Choose the width before the repetition count or lower bound.
    After the scan size is fixed, any family of prime rows fitting
    the block allowance can be excluded from every chosen cofactor. -/
theorem op_sift_window {H : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hH : rc_count Q e o H) :
    ∃ s U i j J F m W, am_mul Q e o t d s ∧ am_mul Q e o s t U ∧ am_mul Q e o l d i ∧
    am_mul Q e o i U j ∧ am_mul Q e o j d J ∧ rc_count Q e o F ∧ (¬ SameRow Q F o) ∧
    rc_count Q e o m ∧ (¬ SameRow Q m o) ∧ am_mul Q e o F m W ∧ rc_count Q e o W ∧
    (¬ SameRow Q W o) ∧
    ∀ T, rc_count Q e o T → (¬ SameRow Q T o) →
    ∃ r, am_mul Q e o W T r ∧
    ∀ b, rc_count Q e o b →
    ∃ Z, rc_count Q e o Z ∧ (¬ SameRow Q Z o) ∧
    ∀ L, rc_count Q e o L → Within Q e o Z L →
    ∃ a k u v, rc_count Q e o a ∧ (¬ SameRow Q a o) ∧ am_mul Q e o J a k ∧
    am_mul Q e o F k u ∧ am_mul Q e o r L u ∧ am_mul Q e o r u v ∧
    (∀ V N A B Y (E : X → Prop), am_mul Q e o J d V → am_mul Q e o V A N →
      rc_count Q e o B → am_mul Q e o N B L → OPRowProduct Q e o E A Y →
      (∀ c, E c → CountPrime Q e o c ∧ Smaller Q e o N c) → OPSiftBudget Q e o d k E a) ∧
    ∀ E, OPSiftBudget Q e o d k E a →
    ∃ j U z l' V, rc_count Q e o j ∧ am_mul Q e o d j u ∧ OPBatch Q e o d o j U ∧
      rc_count Q e o z ∧ (∀ p a, CountPrime Q e o p → CountDvd Q e o p U →
        am_mul Q e o p p a → CongruentCount Q e o a z p) ∧
      IntrinsicSum Q z d l' ∧ OPBatch Q e o l' o j V ∧
    ∃ A C R P', rc_count Q e o A ∧ IntrinsicSum Q A W C ∧ Within Q e o C u ∧
      OPRowProduct Q e o R H P' ∧
      (∀ p, R p → ∃ q, OPChorusEntry Q e o d b T A C j L z V v p q ∧
        ∀ c, CountPrime Q e o c → CountDvd Q e o c q → Smaller Q e o m c ∧ ¬ E c) ∧
      (∀ p r q i, R p → R r → OPNestRead Q e o d b p q → OPNestRead Q e o d b r i →
        (¬ SameRow Q p r) → CountCoprime Q e o q i) ∧
      ∀ i, Smaller Q e o i H → OPNestAvoid Q e o d b R i := by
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
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨h,he⟩ := plus H e
  have hh := rc_succ hH he
  obtain ⟨H',sum⟩ := plus h H
  obtain ⟨h',K,N,m,v,c,g,F,U,Y,E,he',hK,nK,_,hN,kn,hm,nm,jb,ve,
      hg,ng,dg,cover,batch,jx,xy,uy,_⟩ :=
    op_space_width w two three four six eighteen eight scale double (rc_null (o := o) am_refl) (count_add w hh hH sum)
  have twice := (rc_add_step w he sum).mpr he'
  obtain ⟨n,hn',hn⟩ := cd_mul w hh hK
  have dup := ad_right w (an_group w) twice hn hn hN
  have hN' := count_mul w (count_add w hh hh twice) hK hN
  have nN := aq_live w hN (roc_live w (count_add w hh hH sum) he') nK
  have hF := count_mul w hd hg dg
  have nf := aq_live w dg nd ng
  have df : CountDvd Q e o d F := ⟨g,hg,dg⟩
  have gf : CountDvd Q e o g F := ⟨d,hd,aq_comm w dg (cd_axis w hg)⟩
  have mc : Within Q e o m c := within_trans w ⟨o,rc_null am_refl,jb⟩ ⟨e,one,ve⟩
  have stride : ∀ a, rc_count Q e o a → (¬ SameRow Q a o) → Within Q e o a m → CountDvd Q e o a F :=
    fun a ha na am => cd_trans w (cover a ha na (within_trans w am mc)) gf
  obtain ⟨W,hW,fm⟩ := cd_mul w hF hm
  have nW := aq_live w fm nf nm
  refine ⟨s,u',i,j,J,F,m,W,six,eighteen,eight,scale,double,hF,nf,hm,nm,fm,hW,nW,?_⟩
  intro T hT nT
  obtain ⟨G,hG,nt⟩ := cd_mul w hN' hT
  obtain ⟨G',_,nt'⟩ := cd_mul w hn' hT
  obtain ⟨I,_,mi⟩ := cd_mul w hm hT
  have jg := op_reassociate w kn nt mi
  obtain ⟨r,Z,fr,hZ,nZ,scan⟩ :=
    op_sift_block w two three four six eighteen eight scale double kn hg ng dg hN'
      hm nm hT nt (aq_live w nt nN nT) mi hn' nt' dup
  have wr := am_compose w fm mi fr
  have hr := count_mul w hW hT wr
  have nr := aq_live w wr nW nT
  refine ⟨r,wr,?_⟩
  intro b hb
  obtain ⟨a,ha,bb⟩ := cd_mul w hb hb
  obtain ⟨B,be⟩ := (an_group w).reversible.toProbeSum.total a e
  have hB := rc_succ ha be
  obtain ⟨Z',zb⟩ := (an_group w).reversible.toProbeSum.total Z B
  have hZ' := count_add w hZ hB zb
  have nZ' : ¬ SameRow Q Z' o := fun z => nZ (ro_proper w (roc_nonnegative w hZ)
    (roc_nonnegative w hB) ((ag_rows w am_refl am_refl z).mp zb)).1
  refine ⟨Z',hZ',nZ',?_⟩
  intro L hL low
  have nL : ¬ SameRow Q L o := by
    intro lo
    obtain ⟨c,hc,zc⟩ := low
    exact nZ' (ro_proper w (roc_nonnegative w hZ') (roc_nonnegative w hc)
      ((ag_rows w am_refl am_refl lo).mp zc)).1
  have zl := within_trans w ⟨B,hB,zb⟩ low
  have bl := within_trans w ⟨Z,hZ,an_swap w zb⟩ low
  obtain ⟨I',_,tl⟩ := cd_mul w hT hL
  obtain ⟨h',hh',gl⟩ := cd_mul w hG hL
  obtain ⟨k,hk,jh⟩ := cd_mul w hJ hh'
  obtain ⟨u,hu,fk⟩ := cd_mul w hF hk
  obtain ⟨v',_,ru⟩ := cd_mul w hr hu
  have rl := am_compose w fr (am_compose w jg gl jh) fk
  have mk := am_compose w kn (op_reassociate w nt tl gl) jh
  have nu := aq_live w rl nr nL
  have uv := divisor_within w hu (aq_live w ru nr nu) ⟨r,hr,aq_comm w ru (cd_axis w hu)⟩
  have lu := divisor_within w hL nu ⟨r,hr,aq_comm w rl (cd_axis w hL)⟩
  refine ⟨h',k,u,v',hh',aq_live w gl (aq_live w nt nN nT) nL,jh,fk,rl,ru,?_,?_⟩
  · intro V' N' A' B' Y' R' jv va hb' nb prod big
    obtain ⟨B'',hb'',bi⟩ := cd_mul w hb' (count_mul w hm hT mi)
    have nb' := op_reassociate w nb bi (aq_comm w (am_compose w jg gl jh) (cd_axis w hL))
    have nj := aq_live w scale (aq_live w eight (roc_live w ht four) nd)
      (aq_live w eighteen (aq_live w six (roc_live w hd three) nd) (roc_live w hd three))
    exact op_sift_list_scale w two hJ (aq_live w double nj nd) jv va hb'' nb' jh prod big
  intro C cost
  obtain ⟨z,S,V,band,prod,all⟩ := scan L I' h' k u v' hL zl tl gl jh fk ru uv C cost
  exact op_sift_pack (E := C) w two hg dg hF nf df fk uv stride fm batch hm hH hK nK
    he hn jx xy uy hb bb be (within_trans w bl (within_trans w lu uv)) prod hk hT nT nt' lu band mk all

#print axioms op_sift_window
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
