import AbcFoldDifference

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

variable {U V R : X}

/-- A difference of powers records the whole old product in the new
    product. Its radical can increase by at most d times c^(d-1). -/
def AbcFoldPower (Q : X → X → Prop) (e o a b c n r d x y z m s : X) : Prop :=
  rpow_at Q e o a d x ∧ rpow_at Q e o c d z ∧ AbcPoint Q e o x y z m s ∧
  CountDvd Q e o b y ∧ CountDvd Q e o n m ∧
  ∀ t v R U, rc_count Q e o t → IntrinsicSum Q t e d → rpow_at Q e o c t v →
    am_mul Q e o r v R → am_mul Q e o d R U → Within Q e o s U

theorem abc_fold_power (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r) (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) :
    ∃ x y z m s, AbcFoldPower Q e o a b c n r d x y z m s := by
  obtain ⟨hc,nc,_,_,hr,nr,_⟩ := abc_positive w point
  obtain ⟨ha,hb,na,nb,cop,ab,⟨l,al,lc⟩,rad⟩ := point
  obtain ⟨t,ht,td⟩ := (rc_cases hd).resolve_left nd
  obtain ⟨x,ax,hx,nx,_⟩ := abc_power w ha na hd
  obtain ⟨z,cz,hz,nz,_⟩ := abc_power w hc nc hd
  obtain ⟨v,ct,hv,_,_⟩ := abc_power w hc nc ht
  obtain ⟨u,hu,dv⟩ := cd_mul w hd hv
  obtain ⟨y,q,hy,ny,xy,hq,nq,bq,qu⟩ := abc_fold_difference w ha na hb nb ab ht td ax cz ct dv
  have disjoint : CountCoprime Q e o x y := by
    intro g hg gx gy
    rcases hs_row_cases w g e with ge|ne
    · exact ge
    have ng : ¬ SameRow Q g o := by
      obtain ⟨_,_,mul⟩ := gx
      exact fun go => nx ((am_zero w mul).mpr (.inl go))
    obtain ⟨p,hp,pg⟩ := count_prime_factor w hg ng ne
    have pa := abc_prime_of_power w hp ha ax (cd_trans w pg gx)
    have pc := abc_prime_of_power w hp hc cz (cd_trans w pg (cd_add w gx gy xy))
    exact (hp.2.2.1 ((abc_support_coprime w ha hb ab cop).1 p hp.1 pa pc)).elim
  obtain ⟨W,hW,rq⟩ := cd_mul w hr hq
  have old {p : X} (hp : CountPrime Q e o p) (pn : CountDvd Q e o p n) :
      CountDvd Q e o p W :=
    (rad.2 W hW).mp ⟨q,hq,rq⟩ p hp.1 hp.2.1 ((count_image_prime w hp.1 hp.2.1).mp hp) pn
  have sx : AbcSmooth Q e o W x := by
    refine ⟨hx,nx,?_⟩
    intro p hp px
    exact old hp ((abc_support_product w ha hb hc al lc hp).mpr (.inl (abc_prime_of_power w hp ha ax px)))
  have sy : AbcSmooth Q e o W y := by
    refine ⟨hy,ny,?_⟩
    intro p hp py
    rcases count_euclid w hp hb hq bq py with pb|pq
    · exact old hp ((abc_support_product w ha hb hc al lc hp).mpr (.inr (.inl pb)))
    exact cd_trans w pq ⟨r,hr,aq_comm w rq (cd_axis w hq)⟩
  have sz : AbcSmooth Q e o W z := by
    refine ⟨hz,nz,?_⟩
    intro p hp pz
    exact old hp ((abc_support_product w ha hb hc al lc hp).mpr
      (.inr (.inr (abc_prime_of_power w hp hc cz pz))))
  obtain ⟨m,s,out,sW⟩ := abc_smooth_point w hW sx sy disjoint xy sz
  have by' : CountDvd Q e o b y := ⟨q,hq,bq⟩
  refine ⟨x,y,z,m,s,ax,cz,out,by',?_,?_⟩
  · obtain ⟨_,prod,final⟩ := out.2.2.2.2.2.2.1
    exact abc_dvd_product w (abc_dvd_product w (abc_fold_divides w ha nd ax) by' al prod)
      (abc_fold_divides w hc nd cz) lc final
  intro i V R U _ id' cV rV dR
  have ti := (an_group w).cancel (an_swap w td) (an_swap w id') am_refl
  have vV := rpow_congr w ct cV am_refl ti
  have rv := am_move w rV am_refl (am_rev vV) am_refl
  have ru := raq_cross w dv rv dR
  exact within_trans w (divisor_within w out.2.2.2.2.2.2.2.1 (aq_live w rq nr nq) sW)
    (abc_mul_mono w hr hu (abc_within_self w r) qu rq ru)

#print axioms AbcFoldPower
#print axioms abc_fold_power
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
