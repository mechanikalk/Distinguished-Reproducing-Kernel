import BCrSmall

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f : X} {G : X → X → Prop}

/-- First get a lower comparison, then an upper comparison further on.
    While the scaled double total stays nonnegative, its next increment
    cannot carry it below the negative square. A change of sign therefore
    supplies a common endpoint for both comparisons. -/
theorem bcr_cross (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (small : BCrSmall Q e o G) (recur : BExRecur Q e o G) :
    ∀ m c, rc_count Q e o m → ¬ SameRow Q m o → rc_count Q e o c →
      ∃ n u y z, rc_count Q e o n ∧ Smaller Q e o c n ∧ BOTotal Q e o G n u ∧
        am_mul Q e o m u y ∧ am_mul Q e o n n z ∧ Box Q e o y z := by
  intro m c hm nm hc
  let Hit := ∃ n u y z, rc_count Q e o n ∧ Smaller Q e o c n ∧ BOTotal Q e o G n u ∧
    am_mul Q e o m u y ∧ am_mul Q e o n n z ∧ Box Q e o y z
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have rows := bo_sum_data w data
  have check : ∀ i v x t h, rc_count Q e o i → Smaller Q e o c i →
      BOTotal Q e o G i v → am_mul Q e o m v x → am_mul Q e o i i t →
      IntrinsicSum Q x t h → Within Q e o o h → Hit ∨ rc_count Q e o x := by
    intro i v x t h hi ci total mv sq xt oh
    rcases whole_mul w (.inl hm) (bo_signed w rows total) mv with hx|⟨a,ha,ax⟩
    · exact .inr hx
    exact .inl ⟨i,v,x,t,hi,ci,total,mv,sq,a,ha,bmo_loss_cancel w ax (an_swap w xt) oh,.inr ax⟩
  obtain ⟨b,hb,late⟩ := small m hm nm
  obtain ⟨l,hl,after⟩ := bb_middle_after w hb hc
  obtain ⟨n,u,y,z,h,hn,nn,ln,first,mu,sq,yz,oh⟩ := recur m l (.inl hm) hl
  obtain ⟨bl,cl,_⟩ := after l (bo_inside w)
  have cn := bh_then w cl ln
  obtain ⟨b',hb',_,lb⟩ := ln
  have bn := within_trans w bl ⟨b',hb',lb⟩
  rcases check n u y z h hn cn first mu sq yz oh with hit|hy
  · exact hit
  obtain ⟨j,mj⟩ := grp.reversible.onto m o
  obtain ⟨a,v,x,t,s,ha,_,⟨d,hd,_,nd⟩,last,jv,aa,xt,os⟩ := recur j n (.inr ⟨m,hm,mj⟩) hn
  obtain ⟨r,mv,_⟩ := am_total w (cd_axis w hm) v
  have walk : Hit ∨ rc_count Q e o r := by
    refine rc_induct hd (fun k => ∀ i V Y, IntrinsicSum Q n k i → BOTotal Q e o G i V →
      am_mul Q e o m V Y → Hit ∨ rc_count Q e o Y) ?_ ?_ a v r nd last mv
    · intro k ko i V Y nk read mV
      have uv := (bo_sum_data w rows).2.2 n i u V hn nn ((rc_add_zero w ko).mp nk) first read
      exact .inr (count_move w hy (am_congr w mu mV am_refl uv))
    intro k q hk ih kq i V Y nq read mV
    obtain ⟨p,nk⟩ := plus n k
    have hp := count_add w hn hk nk
    have pi' := defect_assoc w nk kq nq
    have hi := rc_succ hp pi'
    have ni : Within Q e o n i := ⟨q,rc_succ hk kq,nq⟩
    obtain ⟨A,old⟩ := bo_exists w rows (rc_null am_refl) hp
    obtain ⟨T,mA,_⟩ := am_total w (cd_axis w hm) A
    rcases ih p A T nk old mA with hit|hT
    · exact .inl hit
    obtain ⟨B,step⟩ := bo_exists w data (rc_null am_refl) hi
    obtain ⟨U,mB,_⟩ := am_total w (cd_axis w hm) B
    obtain ⟨Z,_,ii⟩ := cd_mul w hi hi
    have box := late i B U Z hi (roc_live w hp pi') (within_trans w bn ni) step mB ii
    have TU := ag_distrib w (bk_next w rows hp pi' old step read) mA mB mV
    obtain ⟨L,UL⟩ := grp.reversible.onto U o
    obtain ⟨R,YZ⟩ := plus Y Z
    have LY := bk_upper w (be_neg w UL box)
    have UY : Within Q e o U Y := ⟨T,hT,an_swap w TU⟩
    exact check i V Y Z R hi (bh_up w cn ni) read mV ii YZ
      (bds_harmonic_add w UY LY UL YZ)
  rcases walk with hit|hr
  · exact hit
  have rx := ad_right w grp mj mv jv am_zero_left
  exact ⟨a,v,r,t,ha,bh_up w cn ⟨d,hd,nd⟩,last,mv,aa,
    r,hr,bmo_loss_cancel w rx (an_swap w xt) os,.inl am_refl⟩

#print axioms bcr_cross
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
