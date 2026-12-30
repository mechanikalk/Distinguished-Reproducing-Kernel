import BWnFlatPrice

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
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- On each fixed multiple of the square-root length, the double
    totals differ from the starting total by less than any prescribed
    fraction of the starting square, with one cutoff for all offsets. -/
def BWnFlat (Q : X → X → Prop) (e o : X) (G : X → X → Prop) : Prop :=
  ∀ m C, rc_count Q e o m → ¬ SameRow Q m o → rc_count Q e o C → ¬ SameRow Q C o →
    ∃ b, rc_count Q e o b ∧ ∀ n r l j t x y d u z, rc_count Q e o n → ¬ SameRow Q n o →
      Within Q e o b n → BWnRoot Q e o n r → am_mul Q e o C r l →
      rc_count Q e o j → Within Q e o j l → IntrinsicSum Q n j t →
      BOTotal Q e o G n x → BOTotal Q e o G t y → IntrinsicSum Q x d y →
      am_mul Q e o m d u → am_mul Q e o n n z → Box Q e o u z

theorem bwn_flat (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (chord : BWnChord Q e o G) (slope : BWnSlope Q e o G) : BWnFlat Q e o G := by
  intro m C hm nm hC nC
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨p,two⟩ := plus e e
  have hp := rc_succ (count_one w) two
  have np := ri_two_live w two
  obtain ⟨k,hk,pm⟩ := cd_mul w hp hm
  have nk := aq_live w pm np nm
  obtain ⟨s,hs,Ck⟩ := cd_mul w hC hk
  obtain ⟨b,hb,late⟩ := slope s hs (aq_live w Ck nC nk)
  obtain ⟨D,hD,CC⟩ := cd_mul w hC hC
  obtain ⟨K,hK,Dp⟩ := cd_mul w hD hp
  have nK := aq_live w Dp (aq_live w CC nC nC) np
  obtain ⟨q,hq,Kk⟩ := cd_mul w hK hk
  obtain ⟨c,hc,along⟩ := chord q hq (aq_live w Kk nK nk)
  obtain ⟨A,hA,above⟩ := bb_middle_after w hC hc
  obtain ⟨B,hB,AA⟩ := cd_mul w hA hA
  obtain ⟨E,hE,after⟩ := bb_middle_after w hb hB
  refine ⟨E,hE,?_⟩
  intro n r l j t x y d u z hn nn En root Cr hj jl nj left right xd mu sq
  obtain ⟨bn,Bn,_⟩ := after n En
  obtain ⟨bound,cr,_⟩ := above r (root.2.2 A B hA AA Bn)
  have cl := within_trans w cr (be_mono w root.1 (be_pos w hC nC)
    (am_one_right w (cd_axis w root.1)) (aq_comm w Cr (cd_axis w root.1)))
  have hl := count_mul w hC root.1 Cr
  have hz := count_mul w hn hn sq
  obtain ⟨a,scan⟩ := bo_exists w data (rc_null am_refl) hn
  obtain ⟨b',_,nr⟩ := cd_mul w hn root.1
  obtain ⟨f',sa,_⟩ := am_total w (cd_axis w hs) a
  have small := late n r a f' b' hn nn bn root scan sa nr
  obtain ⟨h,ja,_⟩ := am_total w (cd_axis w hj) a
  obtain ⟨g,kh,_⟩ := am_total w (cd_axis w hk) h
  have first := bwn_flat_slope w hC nC hk Ck hn root Cr hj jl (bo_signed w data scan)
    ja sa nr small kh sq
  obtain ⟨U,xh⟩ := plus x h
  obtain ⟨v,hv⟩ := grp.reversible.onto h d
  obtain ⟨N,nl⟩ := plus n l
  obtain ⟨Y,hY,lN⟩ := cd_mul w hl (count_add w hn hl nl)
  obtain ⟨R,_,Yj⟩ := cd_mul w hY hj
  obtain ⟨Z,_,Kz⟩ := cd_mul w hK hz
  obtain ⟨V,qv,_⟩ := am_total w (cd_axis w hq) v
  have error := along n l N j t a x y h U v V Y R hn hl cl nl hj jl nj scan left right
    ja xh (defect_assoc w xh hv xd) qv lN Yj
  have cap := bwn_flat_price w hC CC two Dp hn root bound Cr nl jl lN Yj sq Kz
  have rows := bo_sum_data w data
  have hd := bpo_diff w (bo_signed w rows right) (bo_signed w rows left) (an_swap w xd)
  have hV := bpo_diff w hd (whole_mul w (.inl hj) (bo_signed w data scan) ja) (an_swap w hv)
  obtain ⟨H,kv,_⟩ := am_total w (cd_axis w hk) v
  have last := be_drop w hK nK hz (whole_mul w (.inl hk) hV kv)
    (bhc_assoc w Kk kv qv) Kz (be_extent w cap error)
  obtain ⟨W,kd,_⟩ := am_total w (cd_axis w hk) d
  exact bb_middle_half w two hm pm hd hz mu kd
    (fun _ zz => be_plus w first last (ag_distrib w hv kh kv kd) zz)

/-- A crossing as late as desired now gives an entire successful run
    whose length grows with the starting endpoint. -/
theorem bwn_runs (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (flat : BWnFlat Q e o G) (small : BCrSmall Q e o G) (recur : BExRecur Q e o G) :
    ∀ m C c, rc_count Q e o m → ¬ SameRow Q m o → rc_count Q e o C → ¬ SameRow Q C o →
      rc_count Q e o c → ∃ n r l, rc_count Q e o n ∧ Smaller Q e o c n ∧
        BWnRoot Q e o n r ∧ am_mul Q e o C r l ∧ ∀ j t x y z, rc_count Q e o j →
          Within Q e o j l → IntrinsicSum Q n j t → BOTotal Q e o G t x →
          am_mul Q e o m x y → am_mul Q e o t t z → Box Q e o y z := by
  intro m C c hm nm hC nC hc
  obtain ⟨p,two⟩ := (an_group w).reversible.toProbeSum.total e e
  obtain ⟨k,hk,pm⟩ := cd_mul w (rc_succ (count_one w) two) hm
  have nk := aq_live w pm (ri_two_live w two) nm
  obtain ⟨b,hb,late⟩ := flat k C hk nk hC nC
  obtain ⟨a,ha,after⟩ := bb_middle_after w hb hc
  obtain ⟨n,u,v,s,hn,an',left,ku,sq,first⟩ := bcr_cross w data small recur k a hk nk ha
  obtain ⟨ba,ca,_⟩ := after a (bo_inside w)
  obtain ⟨r,root⟩ := bwn_root w hn
  obtain ⟨l,_,Cr⟩ := cd_mul w hC root.1
  refine ⟨n,r,l,hn,bh_then w ca an',root,Cr,?_⟩
  obtain ⟨q,hq,nq,aq⟩ := an'
  have nn := (ro_rise w (roc_nonnegative w ha) ⟨roc_nonnegative w hq,nq⟩ aq).2
  have bn := within_trans w ba ⟨q,hq,aq⟩
  intro j t x y z hj jl nj right mx tt
  obtain ⟨d,ud⟩ := (an_group w).reversible.onto u x
  obtain ⟨A,kd,_⟩ := am_total w (cd_axis w hk) d
  obtain ⟨B,kx,_⟩ := am_total w (cd_axis w hk) x
  have last := late n r l j t u x d A s hn nn bn root Cr hj jl nj left right ud kd sq
  exact be_extent w (be_both w hn (count_add w hn hj nj) ⟨j,hj,nj⟩ sq tt)
    (bb_middle_half w two hm pm (bo_signed w (bo_sum_data w data) right)
      (count_mul w hn hn sq) mx kx (fun _ ss => be_plus w first last (ag_distrib w ud ku kd kx) ss))

#print axioms BWnFlat
#print axioms bwn_flat
#print axioms bwn_runs
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
