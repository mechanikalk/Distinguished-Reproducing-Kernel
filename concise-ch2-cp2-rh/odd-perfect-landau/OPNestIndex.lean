import OPNestFan

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f f' a b c d g h i j k l m n p q r s t u v x y z : X}

/-- The even inputs of a mark in the band lie below that mark.
    Their common return fixes one index, so the cofactor occurs
    at the index in the prescribed block. -/
theorem op_nest_index {F : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hf : rc_count Q e o F)
    (nf : ¬ SameRow Q F o) (df : CountDvd Q e o d F)
    (fk : am_mul Q e o F k u) (uv : Within Q e o u v)
    (hit : OPNestHit Q e o F k v p q) (block : OPManyBlock Q e o F k v m p l)
    (hq : rc_count Q e o q) (ym : IntrinsicSum Q y m z) (ml : am_mul Q e o m l z) :
    ∃ a x b n, OPNearHit Q e o F y z q a ∧ am_mul Q e o F a x ∧ am_mul Q e o x x b ∧
      IntrinsicSum Q b e n ∧ am_mul Q e o p q n ∧ OPResidueBand Q e o k a := by
  obtain ⟨hp,vp,a,x,b,n,band,fa,xx,be,pq⟩ := hit
  obtain ⟨_,_,y',z',i,_,ym',ml',bi,_,⟨c,hc,nc,yc⟩,⟨r,hr,ir⟩,s,g,h,fi,ss,ge,ph⟩ := block
  have hd := rc_succ (count_one w) two
  have hx := count_mul w hf band.1 fa
  have hs := count_mul w hf bi.1 fi
  have dx := cd_trans w df ⟨a,band.1,fa⟩
  have ds := cd_trans w df ⟨i,bi.1,fi⟩
  have pn : CountDvd Q e o p n := ⟨q,hq,pq⟩
  have odd : ¬ CountDvd Q e o d p := fun dp =>
    am_one_live w (rc_injective w two ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
      ((op_column_omit w hx dx xx be).1 d hd (cd_self w hd) (cd_trans w dp pn)))
  have xp := op_limit_strict w hx hp.1 (within_trans w (op_within_mul w hf band.2.2 fa fk) uv) vp
  have sp := op_limit_strict w hs hp.1 (within_trans w (op_within_mul w hf bi.2.2 fi fk) uv) vp
  obtain ⟨_,_,_,_,_,_,_,_,_,_,only⟩ := op_single_root w two hp odd ⟨x,b,n,hx,xx,be,pn⟩
  have ia := (am_cancel w nf fi fa).mpr
    (am_trans (only s g h hs ds sp ss ge ph) (am_rev (only x b n hx dx xp xx be pn)))
  have zz := am_congr w ml' ml am_refl am_refl
  have yy := (an_group w).cancel (an_swap w ym') (an_swap w ym) zz
  have qn : CountDvd Q e o q n := ⟨p,hp.1,aq_comm w pq (cd_axis w hq)⟩
  exact ⟨a,x,b,n,⟨band.1,⟨c,hc,nc,(ag_rows w yy am_refl ia).mp yc⟩,
    ⟨r,hr,(ag_rows w ia am_refl zz).mp ir⟩,x,b,n,fa,xx,be,qn⟩,fa,xx,be,pq,band⟩

/-- A common index forces a common large prime, even when
    the two cofactor rows are supplied independently. -/
theorem op_nest_index_unique {F p' q' a' x' b' n' : X} (w : rw_marked Q e o f M D P)
    (hf : rc_count Q e o F) (nf : ¬ SameRow Q F o)
    (fk : am_mul Q e o F k u) (uv : Within Q e o u v)
    (hp : CountPrime Q e o p) (vp : Smaller Q e o v p) (hq : rc_count Q e o q)
    (fa : am_mul Q e o F a x) (xx : am_mul Q e o x x b) (be : IntrinsicSum Q b e n)
    (pq : am_mul Q e o p q n) (band : OPResidueBand Q e o k a)
    (hp' : CountPrime Q e o p') (vp' : Smaller Q e o v p') (hq' : rc_count Q e o q')
    (fa' : am_mul Q e o F a' x') (xx' : am_mul Q e o x' x' b') (be' : IntrinsicSum Q b' e n')
    (pq' : am_mul Q e o p' q' n') (eq : SameRow Q a a') : SameRow Q p p' := by
  have hx := count_mul w hf band.1 fa
  have nx := aq_live w fa nf band.2.1
  have xv := within_trans w (op_within_mul w hf band.2.2 fa fk) uv
  have xp := op_limit_strict w hx hp.1 xv vp
  have xp' := op_limit_strict w hx hp'.1 xv vp'
  have row := am_congr w fa fa' am_refl eq
  have bb := am_congr w xx xx' row row
  have nn := (an_group w).single ((ag_rows w bb am_refl am_refl).mp be) be'
  exact am_rev ((op_large w hx nx xx be hp xp hq pq).2.2.1 p' hp' xp'
    ⟨q',hq',am_move w pq' am_refl am_refl (am_rev nn)⟩)

#print axioms op_nest_index
#print axioms op_nest_index_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
