import BBPass
import BBFactor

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

/-- The difference of two consecutive power columns of the old weights
    is the divisor scan of the corresponding column of the new weights. -/
theorem bb_next (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (unit : G e e) (prev : BBFactors Q e o (BLWeight Q e o G)) :
    BBFactors Q e o (BLWeight Q e o (BODiv Q e o G)) := by
  intro p j b m n x y z hp pow hm pm bm xb ym zn
  have nm := fun mo => pm (cd_zero w hp.1 mo)
  have out := bl_data w (bo_repeat_data w data)
  have src := bl_data w data
  rcases rpow_cases pow with ⟨_,be⟩|⟨k,d,pk,_,pd⟩
  · have xe := out.2.2 b e x e (count_move w (count_one w) (am_rev be))
      (fun bo => am_one_live w (am_trans (am_rev be) bo)) be xb (bl_weight_one w)
    have mn := am_congr w am_one_left bm (am_rev be) am_refl
    exact am_move w am_one_left (am_rev xe) am_refl (out.2.2 m n y z hm nm mn ym zn)
  obtain ⟨hd,nd⟩ := tally_input w ((multiplicity_power w hp pk p).1 am_refl)
  have hb := count_mul w hp.1 hd pd
  have nb := aq_live w pd hp.2.1 nd
  have rx := am_star_axis w (whole_real w (out.2.1 b x hb nb xb))
  have col := bb_pass_data w out hb nb
  refine bb_cancel w (ba_ones w) am_refl out col hp rx ?_ hm pm ym ⟨n,bm,zn⟩
  intro a u v ha pa left right
  have na := fun ao => pa (cd_zero w hp.1 ao)
  have old := bl_shift w data unit
  obtain ⟨s,hs,da⟩ := cd_mul w hd ha
  obtain ⟨t,ht,ba⟩ := cd_mul w hb ha
  have ns := aq_live w da nd na
  have nt := aq_live w ba nb na
  obtain ⟨l,dl⟩ := src.1 d hd nd
  obtain ⟨r,br⟩ := src.1 b hb nb
  obtain ⟨i,ai⟩ := src.1 a ha na
  obtain ⟨q,sq⟩ := src.1 s hs ns
  obtain ⟨c,tc⟩ := src.1 t ht nt
  have lx := bl_power w data unit hp pk pd dl xb br
  have li := prev p k d a s l i q hp pk ha pa da dl ai sq
  have ri := prev p j b a t r i c hp pow ha pa ba br ai tc
  obtain ⟨U,sU⟩ := (bo_repeat_data w out).1 s hs ns
  obtain ⟨V,tV⟩ := (bo_repeat_data w out).1 t ht nt
  obtain ⟨W,aW⟩ := (bo_repeat_data w out).1 a ha na
  obtain ⟨R,aR⟩ := (bo_repeat_data w col).1 a ha na
  have ui := am_trans (ba_fold_column w out ha na (bo_inside w) left aW) (old a W i ha na aW ai)
  have vr := ba_fold_column w col ha na (bo_inside w) right aR
  have qv := (ag_rows w (old s U q hs ns sU sq) (am_rev vr) (old t V c ht nt tV tc)).mp
    (bb_pass w out hp pk pd ha pa da ba sU tV aR)
  obtain ⟨h,xi,_⟩ := am_total w rx i
  exact am_move w xi am_refl (am_rev ui) ((an_group w).cancel
    (ad_right w (an_group w) lx li xi ri) qv am_refl)

#print axioms bb_next
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
