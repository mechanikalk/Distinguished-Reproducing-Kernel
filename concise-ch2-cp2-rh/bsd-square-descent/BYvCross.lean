import BYvSearch

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f m c j N : X} {G : X → X → Prop}

/-- The two comparisons may occur in either order. Start with the
    sign supplied by the earlier endpoint. Each step stays inside the
    same interval and cannot jump across the entire square box. -/
theorem byv_cross (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hm : rc_count Q e o m)
    (mj : IntrinsicSum Q m j o)
    (late : ∀ i B U Z, rc_count Q e o i → ¬ SameRow Q i o → Smaller Q e o c i →
      BOScan Q e o G o i B → am_mul Q e o m B U → am_mul Q e o i i Z → Box Q e o U Z)
    (pos : BYvAbove Q e o G m c N) (neg : BYvAbove Q e o G j c N) :
    ∃ n u y z, rc_count Q e o n ∧ Smaller Q e o c n ∧ Within Q e o n N ∧
      BOTotal Q e o G n u ∧ am_mul Q e o m u y ∧ am_mul Q e o n n z ∧ Box Q e o y z := by
  let Hit := fun k => ∃ n u y z, rc_count Q e o n ∧ Smaller Q e o c n ∧ Within Q e o n N ∧
    BOTotal Q e o G n u ∧ am_mul Q e o k u y ∧ am_mul Q e o n n z ∧ Box Q e o y z
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have rows := bo_sum_data w data
  have travel : ∀ k l, Whole Q e o k → IntrinsicSum Q k l o →
      (∀ i B U Z, rc_count Q e o i → ¬ SameRow Q i o → Smaller Q e o c i →
        BOScan Q e o G o i B → am_mul Q e o k B U → am_mul Q e o i i Z → Box Q e o U Z) →
      ∀ n u y z h a v x t s, rc_count Q e o n → ¬ SameRow Q n o → Smaller Q e o c n →
        BOTotal Q e o G n u → am_mul Q e o k u y → am_mul Q e o n n z →
        IntrinsicSum Q y z h → Within Q e o o h →
        rc_count Q e o a → Within Q e o n a → Within Q e o a N →
        BOTotal Q e o G a v → am_mul Q e o l v x → am_mul Q e o a a t →
        IntrinsicSum Q x t s → Within Q e o o s → Hit k := by
    intro k l hk kl small n u y z h a v x t s hn nn cn first ku sq yz oh ha na aN last lv aa xt os
    have axis := am_star_axis w (whole_real w hk)
    have check : ∀ i V Y Z R, rc_count Q e o i → Smaller Q e o c i → Within Q e o i N →
        BOTotal Q e o G i V → am_mul Q e o k V Y → am_mul Q e o i i Z →
        IntrinsicSum Q Y Z R → Within Q e o o R → Hit k ∨ rc_count Q e o Y := by
      intro i V Y Z R hi ci iN total kV ii YZ oR
      rcases whole_mul w hk (bo_signed w rows total) kV with hY|⟨b,hb,bY⟩
      · exact .inr hY
      exact .inl ⟨i,V,Y,Z,hi,ci,iN,total,kV,ii,b,hb,bmo_loss_cancel w bY (an_swap w YZ) oR,.inr bY⟩
    rcases check n u y z h hn cn (within_trans w na aN) first ku sq yz oh with hit|hy
    · exact hit
    obtain ⟨d,hd,nd⟩ := na
    obtain ⟨r,kv,_⟩ := am_total w axis v
    have walk : Hit k ∨ rc_count Q e o r := by
      refine rc_induct hd (fun b => ∀ i V Y, IntrinsicSum Q n b i → Within Q e o i N →
        BOTotal Q e o G i V → am_mul Q e o k V Y → Hit k ∨ rc_count Q e o Y)
        ?_ ?_ a v r nd aN last kv
      · intro b bo i V Y nb _ read kV
        have uv := (bo_sum_data w rows).2.2 n i u V hn nn ((rc_add_zero w bo).mp nb) first read
        exact .inr (count_move w hy (am_congr w ku kV am_refl uv))
      intro b q hb ih bq i V Y nq iN read kV
      obtain ⟨p,nb⟩ := plus n b
      have hp := count_add w hn hb nb
      have pi' := defect_assoc w nb bq nq
      have hi := rc_succ hp pi'
      have ci := bh_up w cn ⟨q,rc_succ hb bq,nq⟩
      obtain ⟨A,old⟩ := bo_exists w rows (rc_null am_refl) hp
      obtain ⟨T,kA,_⟩ := am_total w axis A
      rcases ih p A T nb (within_trans w ⟨e,count_one w,pi'⟩ iN) old kA with hit|hT
      · exact .inl hit
      obtain ⟨B,step⟩ := bo_exists w data (rc_null am_refl) hi
      obtain ⟨U,kB,_⟩ := am_total w axis B
      obtain ⟨Z,_,ii⟩ := cd_mul w hi hi
      have box := small i B U Z hi (roc_live w hp pi') ci step kB ii
      have TU := ag_distrib w (bk_next w rows hp pi' old step read) kA kB kV
      obtain ⟨L,UL⟩ := grp.reversible.onto U o
      obtain ⟨R,YZ⟩ := plus Y Z
      have LZ := bk_upper w (be_neg w UL box)
      have UY : Within Q e o U Y := ⟨T,hT,an_swap w TU⟩
      exact check i V Y Z R hi ci iN read kV ii YZ (bds_harmonic_add w UY LZ UL YZ)
    rcases walk with hit|hr
    · exact hit
    have rx := ad_right w grp kl kv lv am_zero_left
    exact ⟨a,v,r,t,ha,bh_up w cn ⟨d,hd,nd⟩,aN,last,kv,aa,
      r,hr,bmo_loss_cancel w rx (an_swap w xt) os,.inl am_refl⟩
  obtain ⟨n,u,y,z,h,hn,nn,cn,nN,first,mu,sq,yz,oh⟩ := pos
  obtain ⟨a,v,x,t,s,ha,na,ca,aN,last,jv,aa,xt,os⟩ := neg
  obtain ⟨d,hd,nd|ad⟩ := rc_distance w hn ha
  · exact travel m j (.inl hm) mj late n u y z h a v x t s hn nn cn first mu sq yz oh
      ha ⟨d,hd,nd⟩ aN last jv aa xt os
  have back : Hit j := by
    refine travel j m (.inr ⟨m,hm,mj⟩) (an_swap w mj) ?_ a v x t s n u y z h
      ha na ca last jv aa xt os hn ⟨d,hd,ad⟩ nN first mu sq yz oh
    intro i B U Z hi ni ci step jB ii
    obtain ⟨T,mB,_⟩ := am_total w (cd_axis w hm) B
    exact be_neg w (ad_right w grp mj mB jB am_zero_left) (late i B T Z hi ni ci step mB ii)
  obtain ⟨i,V,Y,Z,hi,ci,iN,read,jV,ii,box⟩ := back
  obtain ⟨R,mV,_⟩ := am_total w (cd_axis w hm) V
  exact ⟨i,V,R,Z,hi,ci,iN,read,mV,ii,be_neg w (ad_right w grp (an_swap w mj) jV mV am_zero_left) box⟩

#print axioms byv_cross
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
