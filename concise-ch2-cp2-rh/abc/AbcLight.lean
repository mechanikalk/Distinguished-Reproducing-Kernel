import AbcLabelCopies
import AbcSpareWidth
import AbcMass
import AbcPerPrime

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

variable {F B H W Y A U : X}

/-- Read the same endpoint as (B^h)^v and (B^v)^h.
    Thus the power cutoff fits one extra digit of radix B^v. -/
theorem abc_light_label (w : rw_marked Q e o f M D P)
    (hB : rc_count Q e o B) (nB : ¬ SameRow Q B o) (nh : ¬ SameRow Q h o)
    (bh : rpow_at Q e o B h H) (bv : rpow_at Q e o B v A)
    (hY : rc_count Q e o Y) (yH : Within Q e o Y H)
    (hit : AbcLight Q e o h v k Y a b j) :
    rc_count Q e o j ∧ (¬ SameRow Q j o) ∧ Within Q e o j A ∧
      ∃ c, AbcRange Q e o H H a b c := by
  obtain ⟨⟨hj,nj,c,n,r,x,y,z,point,cy,ck,rk,jy,zx⟩,u,t,ju,yt,ut⟩ := hit
  obtain ⟨g,hg,_,rg⟩ := (abc_mass_support w point hj nj ck rk jy zx).1
  have cH := within_trans w cy yH
  refine ⟨hj,nj,?_,c,n,r,point,cH,within_trans w ⟨g,hg,rg⟩ cH⟩
  have hH := abc_power_count w hB bh
  have hA := abc_power_count w hB bv
  obtain ⟨p,_,Hp,_⟩ := rpow_total w (cd_axis w hH) (rpow_count bv)
  obtain ⟨q,_,Aq,_⟩ := rpow_total w (cd_axis w hA) (rpow_count bh)
  have pq := abc_swap_indices w (rpow_count bh) (rpow_count bv) bh bv Hp Aq
  have Ap := rpow_move w Aq am_refl am_refl (am_rev pq)
  exact (abc_order w hj hA).resolve_right fun aj =>
    read_no_back w (abc_power_strict w hA (abc_power_live w hB nB bv) hj nj aj nh Ap ju)
      (within_trans w ut (abc_power_mono w hY hH yH yt Hp))

/-- The same cutoff and count bound work at every exponent. -/
def AbcLightSparse (Q : X → X → Prop) (e o h v : X) : Prop :=
  ∀ L, rc_count Q e o L →
    ∃ z, rc_count Q e o z ∧ (¬ SameRow Q z o) ∧
      ∀ Y, rc_count Q e o Y → Smaller Q e o z Y →
        ∃ W T, rc_count Q e o W ∧ (¬ SameRow Q W o) ∧ am_mul Q e o L W T ∧
          Smaller Q e o T Y ∧ ∀ k, rc_count Q e o k →
            AbcAtMost Q e o W (AbcLight Q e o h v k Y)

/-- The selected pair and the predecessor of j occupy at most k+v
    places in the same base. The remaining place absorbs the loss from
    rounding the height ceiling. -/
theorem abc_light_sparse (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e F) (hl : rc_count Q e o l) (nl : ¬ SameRow Q l o)
    (hp : rc_count Q e o p) (hq : rc_count Q e o q)
    (survey : AbcSurvey Q e o F l p q h u d k) (hu : SameRow Q h u)
    (hv : rc_count Q e o v) (kv : IntrinsicSum Q k v i) (ih : IntrinsicSum Q i e h) :
    AbcLightSparse Q e o h v := by
  obtain ⟨span,hh,_,hd,hk,_⟩ := survey
  have hi := count_add w hk hv kv
  have nh := roc_live w hi ih
  have less : Smaller Q e o i h := ⟨e,count_one w,am_one_live w,ih⟩
  intro L hL
  obtain ⟨z,hz,nz,room⟩ := abc_ceiling_room w two hd hh hi less L hL
  refine ⟨z,hz,nz,?_⟩
  intro Y hY zY
  obtain ⟨B,H,U,T,hB,FB,dB,bh,yH,bi,hU,nU,lu,ty⟩ := room Y hY zY
  refine ⟨U,T,hU,nU,lu,ty,?_⟩
  have nB := abc_digits_base_live w (abc_slot_split w hB (count_one w) (count_one w) two FB).1
  obtain ⟨W,bk,hW,_⟩ := abc_power w hB nB hk
  obtain ⟨A,bv,hA,_⟩ := abc_power w hB nB hv
  have aw := (rpow_add_iff w bv bk (an_swap w kv)).mp bi
  have cover := abc_coverage w hl nl hp hq span two hB FB dB bh (rpow_move w bh am_refl hu am_refl) bk
  intro m _
  exact abc_label_copies w two hB cover hW hA aw
    (fun _ _ _ => abc_light_label w hB nB nh bh bv hY yH)

#print axioms abc_light_label
#print axioms AbcLightSparse
#print axioms abc_light_sparse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
