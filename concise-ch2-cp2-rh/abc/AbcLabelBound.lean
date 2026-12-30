import AbcLabel
import AbcSpan
import AbcWidthPair
import AbcWordPair

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d h k l n p q r u B F H R W : X}

/-- The height and radical ceilings bound the total of the three
    column widths. Encode a pair within the two-column allowance,
    using the initial place to record which pair was chosen. -/
theorem abc_label_bound (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r) (hl : rc_count Q e o l) (nl : ¬ SameRow Q l o)
    (hp : rc_count Q e o p) (hq : rc_count Q e o q)
    (span : AbcSpan Q e o l p q h u d k) (two : IntrinsicSum Q e e F)
    (hB : rc_count Q e o B) (FB : Smaller Q e o F B) (dB : Smaller Q e o d B)
    (bh : rpow_at Q e o B h H) (br : rpow_at Q e o B u R) (bw : rpow_at Q e o B k W)
    (cH : Within Q e o c H) (rR : Within Q e o r R) :
    ∃ j, rc_count Q e o j ∧ Smaller Q e o j W ∧ AbcLabel Q e o B l F a b c j := by
  have eB := (abc_slot_split w hB (count_one w) (count_one w) two FB).1
  have sum := point.2.2.2.2.2.1
  obtain ⟨m,hm,ml⟩ := (rc_cases hl).resolve_left nl
  obtain ⟨s,⟨A,C,E,T,_,_,_,ga,gb,gc,AC,TE⟩,cost⟩ := abc_triple_cost w point hm ml
  have groups : AbcFactorTriple Q e o l a b c s := ⟨A,C,E,T,ga,gb,gc,AC,TE⟩
  obtain ⟨v,cols⟩ := abc_columns_exists w hB eB point.1 point.2.1 sum bh cH groups
  obtain ⟨ql,P',t,i,j,z,pp,ip,pq,tt,ll,ii,dj,zk⟩ := span
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨L,il⟩ := plus i l
  obtain ⟨g,dt⟩ := plus d t
  have floor := (abc_columns_bounds w hB eB ll il cols).2.1
  have vg := abc_volume_width w point cost nl hB eB ql pp ip pq tt dt hq bh br cH rR floor
  obtain ⟨_,_,_,_,x,y,Z,_,⟨_,ax,_⟩,⟨_,by',_⟩,⟨_,cz,_⟩,_,_,xy,rz⟩ := cols
  obtain ⟨_,bx,_⟩ := (abc_layout_bounds w hB eB ax).2.1.2
  obtain ⟨_,by'',_⟩ := (abc_layout_bounds w hB eB by').2.1.2
  obtain ⟨_,bz,_⟩ := (abc_layout_bounds w hB eB cz).2.1.2
  rcases abc_width_pair w (rpow_count bx) (rpow_count by'') (rpow_count bz)
      (count_add w hp hq pq) xy rz tt dt vg with ⟨_,ab,ad⟩|⟨_,ac,ad⟩|⟨_,bc,bd⟩
  · have oB : Smaller Q e o o B := ⟨B,hB,abc_digits_base_live w eB,
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) B).1⟩
    obtain ⟨J,hJ,jW,pair⟩ := abc_word_pair w hB eB hl ax by' ab ad dB ll ii dj zk bw
      (rc_null am_refl) oB
    exact ⟨J,hJ,jW,sum,.inl pair⟩
  · obtain ⟨J,hJ,jW,pair⟩ := abc_word_pair w hB eB hl ax cz ac ad dB ll ii dj zk bw
      (count_one w) eB
    exact ⟨J,hJ,jW,sum,.inr (.inl pair)⟩
  obtain ⟨J,hJ,jW,pair⟩ := abc_word_pair w hB eB hl by' cz bc bd dB ll ii dj zk bw
    (rc_succ (count_one w) two) FB
  exact ⟨J,hJ,jW,sum,.inr (.inr pair)⟩

#print axioms abc_label_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
