import BRcReverse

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
variable {E₀ : X → Prop}

/-- Once the original row fades, the same two cutoffs work for
    every nonempty product and both complementary readings. -/
theorem brc_forward (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hh : rc_count Q e o h)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (ds : IntrinsicSum Q d e s)
    (gap : BRcGap Q e o A B h d s t)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (thin : BOThin Q e o G) (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o) :
    ∃ b c, rc_count Q e o b ∧ rc_count Q e o c ∧
      ∀ j u n, BRcProduct Q e o t j u → ¬ SameRow Q j o →
        rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n → (BRcWindow Q e o c u n ∨ Within Q e o c j) →
        (∀ H z, BORepeat Q e o (BFsKeep Q o (CountDvd Q e o u) (BUCoeff Q e o A B h)) i H →
          BOTotal Q e o H n z → BEBox Q e o k e n z) ∧
        ∀ I y, BORepeat Q e o (BFsKeep Q o (fun v => ¬ CountDvd Q e o u v) (BUCoeff Q e o A B h)) i I →
          BOTotal Q e o I n y → BEBox Q e o k e n y := by
  have data := bu_data w (bu_law w hA hB hh)
  have one := count_one w
  have hs := rc_succ hd ds
  obtain ⟨q,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have hq := rc_succ one two
  have nq := ri_two_live w two
  obtain ⟨a,ha,qk⟩ := cd_mul w hq hk
  obtain ⟨l,_,sa⟩ := cd_mul w hs ha
  obtain ⟨b,hb,late⟩ := (be_after w).mp thin a ha (aq_live w qk nq nk)
  have src := (bo_layer w data path).2
  obtain ⟨b₁,hb₁,tail⟩ := (be_after w).mp thin e one (am_one_live w)
  obtain ⟨r,hr,first⟩ := be_prefix w src one hb₁
  obtain ⟨g,rg⟩ := (an_group w).reversible.toProbeSum.total r e
  have hg := rc_succ hr rg
  have ng := roc_live w hr rg
  have globalBound : ∀ n z, rc_count Q e o n → BOTotal Q e o G n z → BEBox Q e o e g n z := by
    intro n z hn read
    rcases hs_row_cases w n o with no|nn
    · exact be_blank w one hg no read
    obtain ⟨v,hv,nv|bv⟩ := rc_distance w hn hb₁
    · exact be_more w hn ⟨e,one,rg⟩ (first n z hn nn ⟨v,hv,nv⟩ read)
    exact be_more w hn (be_pos w hg ng) (tail n z hn nn ⟨v,hv,bv⟩ read)
  obtain ⟨t',ht',long⟩ := brc_long w hA hB hh hd nd ds gap path hg ng globalBound ha
  obtain ⟨c,hc,back⟩ := brc_start w hb
  obtain ⟨l',hl',after⟩ := bb_middle_after w hc ht'
  refine ⟨b,l',hb,hl',?_⟩
  intro j u n prod nj hn nn bn good
  obtain ⟨_,hu,nu⟩ := brc_data w prod
  have ok := bic_test w hu
  obtain ⟨v,_,un⟩ := cd_mul w hu hn
  have nv := divisor_within w hn (aq_live w un nu nn) ⟨u,hu,aq_comm w un (cd_axis w hn)⟩
  have step : ∀ H z, BORepeat Q e o (BFsKeep Q o (CountDvd Q e o u) (BUCoeff Q e o A B h)) i H →
      BOTotal Q e o H n z → BEBox Q e o a e n z := by
    intro H z part read
    rcases good with window|lj
    case inr => exact long j u H n z prod (after j lj).2.1 part hn read
    have active := brc_earlier w hu hl' (after l' (bo_inside w)).1 window
    have src := (bo_layer w (bfs_keep w data ok) part).2
    refine be_reduce w hs (roc_live w hd ds) ha one hn (bo_signed w (bo_sum_data w src) read)
      sa (am_one_right w (cd_axis w hs)) (be_more w hn ⟨e,one,ds⟩
        (brc_shrink w hA hB hh hd nd ds gap path ha one hn sa (am_one_right w (cd_axis w hd))
          hc ?_ prod nj un part hn nv active read))
    intro m x hm _ bound obs
    rcases hs_row_cases w m o with mo|nm
    · exact be_blank w ha one mo obs
    exact late m x hm nm (back m hm bound) obs
  constructor
  · intro H z part read
    have src := (bo_layer w (bfs_keep w data ok) part).2
    exact be_shrink w hq nq hk one hn (bo_signed w (bo_sum_data w src) read)
      qk (step H z part read)
  intro I y rest other
  have out := (bo_layer w (bfs_keep w data (bfs_neg ok)) rest).2
  obtain ⟨x,total⟩ := (bo_sum_data w (bo_sum_data w src)).1 n hn nn
  obtain ⟨H,z,part,read,add⟩ := bic_parts w data path hu rest hn nn total other
  exact be_reduce w hq nq hk one hn (bo_signed w (bo_sum_data w out) other) qk
    (am_one_right w (cd_axis w hq))
    (be_diff w ha one one (late n x hn nn bn total) (step H z part read) (an_swap w add) two)

theorem brc_window (w : rw_marked Q e o f M D P) (hn : rc_count Q e o n)
    (uu : am_mul Q e o u u x) (xr : am_mul Q e o x r v) (vn : Within Q e o v n) :
    BRcWindow Q e o r u n := by
  refine brc_late w hn ?_
  intro x' v' uu' xr'
  have eq := am_congr w xr' xr (am_congr w uu' uu am_refl am_refl) am_refl
  exact within_trans w ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr eq⟩ vn

/-- Every positive multiplicity is allowed. There is no premise about
    the growth of the full row or about the existence of a chain. -/
theorem brc_recover (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hh : rc_count Q e o h)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (ds : IntrinsicSum Q d e s)
    (gap : BRcGap Q e o A B h d s t)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) :
    BOThin Q e o G ↔ BRcSome Q e o A B h i t := by
  refine ⟨?_,brc_reverse w hA hB hh hd nd ds gap path⟩
  intro thin k hk nk b hb
  obtain ⟨a,c,ha,hc,both⟩ := brc_forward w hA hB hh hd nd ds gap path thin hk nk
  have data := bu_data w (bu_law w hA hB hh)
  obtain ⟨u,hp,pt,_⟩ := bce_prime w ht nt (count_one w)
  have hu := hp.1
  have prod := (brc_power w hp pt (rpow_one w (cd_axis w hu))).2 (am_one_live w)
  obtain ⟨x,hx,uu⟩ := cd_mul w hu hu
  obtain ⟨y,hy,xb⟩ := cd_mul w hx hb
  obtain ⟨z,hz,xc⟩ := cd_mul w hx hc
  obtain ⟨l,hl,first⟩ := bb_middle_after w ha hu
  obtain ⟨m,hm,second⟩ := bb_middle_after w hy hz
  obtain ⟨g,hg,last⟩ := bb_middle_after w hl hm
  obtain ⟨I,rest⟩ := bo_supply (F:=BFsKeep Q o (fun v => ¬ CountDvd Q e o u v) (BUCoeff Q e o A B h)) (bo_layer w data path).1
  have out := (bo_layer w (bfs_keep w data (bfs_neg (bic_test w hu))) rest).2
  refine ⟨g,hg,?_⟩
  intro n hn nn gn
  obtain ⟨ln,mn,_⟩ := last n gn
  obtain ⟨an,un,_⟩ := first n ln
  obtain ⟨yn,zn,_⟩ := second n mn
  obtain ⟨v,obs⟩ := (bo_sum_data w (bo_sum_data w out)).1 n hn nn
  exact ⟨e,u,I,v,prod,am_one_live w,un,.inl (brc_window w hn uu xb yn),rest,obs,
    (both e u n prod (am_one_live w) hn nn an (.inl (brc_window w hn uu xc zn))).2 I v rest obs⟩

#print axioms brc_forward
#print axioms brc_window
#print axioms brc_recover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
