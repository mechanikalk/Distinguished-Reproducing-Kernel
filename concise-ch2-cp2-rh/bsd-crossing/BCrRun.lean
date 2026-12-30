import BCrCross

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

/-- On a block starting at n and ending at n + l, test the first
    double total and all subsequent increments at (l + 1)m. For any
    endpoint x in the block, the initial cost and each added cost are
    bounded by x squared. The same n serves the whole block. -/
theorem bcr_run (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (small : BCrSmall Q e o G) (recur : BExRecur Q e o G) :
    ∀ m c l, rc_count Q e o m → ¬ SameRow Q m o → rc_count Q e o c → rc_count Q e o l →
      ∃ n b, rc_count Q e o n ∧ Smaller Q e o c n ∧ IntrinsicSum Q n l b ∧
        ∀ x u y z, rc_count Q e o x → Within Q e o n x → Within Q e o x b →
          BOTotal Q e o G x u → am_mul Q e o m u y → am_mul Q e o x x z → Box Q e o y z := by
  intro m c l hm nm hc hl
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have rows := bo_sum_data w data
  obtain ⟨L,lL⟩ := plus l e
  have hL := rc_succ hl lL
  have nL := roc_live w hl lL
  obtain ⟨p,hp,Lm⟩ := cd_mul w hL hm
  have np := aq_live w Lm nL nm
  obtain ⟨a,ha,late⟩ := small p hp np
  obtain ⟨C,hC,after⟩ := bb_middle_after w ha hc
  obtain ⟨n,V,Y,Z,hn,Cn,first,pV,sq,hit⟩ := bcr_cross w data small recur p C hp np hC
  obtain ⟨aC,cC,_⟩ := after C (bo_inside w)
  obtain ⟨b,nb⟩ := plus n l
  refine ⟨n,b,hn,bh_then w cC Cn,nb,?_⟩
  obtain ⟨g,hg,ng,Cg⟩ := Cn
  have nn := (ro_rise w (roc_nonnegative w hC) ⟨roc_nonnegative w hg,ng⟩ Cg).2
  have an' := within_trans w aC ⟨g,hg,Cg⟩
  rintro x u y z hx ⟨d,hd,nd⟩ xb total mu xx
  have hz := count_mul w hx hx xx
  have nx : Within Q e o n x := ⟨d,hd,nd⟩
  have walk : ∀ i v t r s, IntrinsicSum Q n d i → Within Q e o i x →
      BOTotal Q e o G i v → am_mul Q e o p v t → IntrinsicSum Q d e r →
      am_mul Q e o r z s → Box Q e o t s := by
    refine rc_induct hd (fun k => ∀ i v t r s, IntrinsicSum Q n k i → Within Q e o i x →
      BOTotal Q e o G i v → am_mul Q e o p v t → IntrinsicSum Q k e r →
      am_mul Q e o r z s → Box Q e o t s) ?_ ?_
    · intro k ko i v t r s nk _ read pv kr rz
      have Vv := (bo_sum_data w rows).2.2 n i V v hn nn ((rc_add_zero w ko).mp nk) first read
      have zs := am_congr w am_one_left rz ((rc_add_zero w ko).mp (an_swap w kr)) am_refl
      exact bo_box w (am_congr w pV pv am_refl Vv) (be_extent w
        (be_both w hn hx nx sq (am_move w xx am_refl am_refl zs)) hit)
    intro k q hk ih kq i v t r s nq ix read pv qr rz
    obtain ⟨j,nk⟩ := plus n k
    have hj := count_add w hn hk nk
    have ji := defect_assoc w nk kq nq
    have hi := rc_succ hj ji
    have ni : Within Q e o n i := ⟨q,rc_succ hk kq,nq⟩
    obtain ⟨A,old⟩ := bo_exists w rows (rc_null am_refl) hj
    obtain ⟨U,pA,_⟩ := am_total w (cd_axis w hp) A
    obtain ⟨B,step⟩ := bo_exists w data (rc_null am_refl) hi
    obtain ⟨W,pB,_⟩ := am_total w (cd_axis w hp) B
    obtain ⟨R,_,qz⟩ := cd_mul w (rc_succ hk kq) hz
    obtain ⟨T,_,ii⟩ := cd_mul w hi hi
    have prev := ih j A U q R nk (within_trans w ⟨e,count_one w,ji⟩ ix) old pA kq qz
    have add := be_extent w (be_both w hi hx ix ii xx)
      (late i B W T hi (roc_live w hj ji) (within_trans w an' ni) step pB ii)
    exact be_plus w prev add (ag_distrib w (bk_next w rows hj ji old step read) pA pB pv)
      (ad_right w grp qr qz am_one_left rz)
  obtain ⟨r,dr⟩ := plus d e
  obtain ⟨s,_,rz⟩ := cd_mul w (rc_succ hd dr) hz
  obtain ⟨S,_,Lz⟩ := cd_mul w hL hz
  obtain ⟨t,pu,_⟩ := am_total w (cd_axis w hp) u
  have dl := be_skip w (an_swap w nd) (an_swap w nb) xb
  have rL := bds_harmonic_add w dl (bo_inside w) dr lL
  have sS := be_mono w hz rL (aq_comm w rz (cd_axis w hz)) (aq_comm w Lz (cd_axis w hz))
  exact be_drop w hL nL hz (whole_mul w (.inl hm) (bo_signed w rows total) mu)
    (bhc_assoc w Lm mu pu) Lz (be_extent w sS (walk x u t r s nd (bo_inside w) total pu dr rz))

#print axioms bcr_run
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
