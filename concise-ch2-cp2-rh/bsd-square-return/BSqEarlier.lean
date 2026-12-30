import BSqBase
import BSqWindows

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

/-- At a single late endpoint compare the residual on the powers
    with the full signed total. Their difference reads the complement. -/
theorem bsq_residual (w : rw_marked Q e o f M D P)
    (left : BOData Q e o V) (right : BOData Q e o W) (full : BOData Q e o H)
    (add : BGeAdd Q e o V W H)
    (hm : rc_count Q e o m) (hv : rc_count Q e o v) (hu : rc_count Q e o u)
    (two : IntrinsicSum Q e e d) (four : am_mul Q e o d d g)
    (gm : am_mul Q e o g m k) (ku : am_mul Q e o k u a) (nk : ¬ SameRow Q k o)
    (rate : BGeRate Q e o v u V) :
    ∃ b, rc_count Q e o b ∧ ∀ n, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n →
      (∀ x y z, BOTotal Q e o H n x → am_mul Q e o a x y → am_mul Q e o n n z →
        Box Q e o y z) → BSqCheck Q e o m v u n W := by
  have hd := rc_succ (count_one w) two
  have hg := count_mul w hd hd four
  have ng := aq_live w four (ri_two_live w two) (ri_two_live w two)
  have hk := count_mul w hg hm gm
  obtain ⟨R,src,thin,measure⟩ := bge_measure w left hv hu rate
  obtain ⟨b,hb,late⟩ := thin k hk nk
  refine ⟨b,hb,?_⟩
  intro n hn nn bn small x t y z r s tx tri ux vt yz mr
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨q,_,nq⟩ := cd_mul w hn hn
  obtain ⟨l,tt⟩ := plus t t
  obtain ⟨ht,_,_,ql⟩ := bgb_triangle w hn nn nq tri tt
  have hr := whole_add w (whole_mul w (.inl hu) (bo_signed w (bo_sum_data w right) tx) ux)
    (.inl (count_mul w hv ht vt)) yz
  have hs := whole_mul w (.inl hm) hr mr
  obtain ⟨A,tA⟩ := bo_exists w (bo_sum_data w left) (rc_null am_refl) hn
  obtain ⟨B,tB⟩ := bo_exists w (bo_sum_data w full) (rc_null am_refl) hn
  obtain ⟨E,tE⟩ := bo_exists w (bo_sum_data w src) (rc_null am_refl) hn
  obtain ⟨U,uA,_⟩ := am_total w (cd_axis w hu) A
  obtain ⟨Y,uB,_⟩ := am_total w (cd_axis w hu) B
  have EZ := measure n A t E U z tA tri tE uA vt
  have Ax := (bfs_totals w left right full add).1 n A x B tA tx tB
  have Er := az_rotate w EZ (an_swap w yz) (ag_distrib w Ax uA ux uB)
  obtain ⟨L,kE,_⟩ := am_total w (cd_axis w hk) E
  obtain ⟨T,kY,_⟩ := am_total w (cd_axis w hk) Y
  obtain ⟨S,gs,_⟩ := am_total w (cd_axis w hg) s
  have LS := ag_distrib w Er kE (am_compose w gm mr gs) kY
  have err := late n E L q hn nn bn tE kE nq
  have tot := small B T q tB (am_compose w ku uB kY) nq
  obtain ⟨J,qq⟩ := plus q q
  obtain ⟨I,ll⟩ := plus l l
  have gt := am_compose w four ((ri_double w two).mpr tt) ((ri_double w two).mpr ll)
  exact be_drop w hg ng ht hs gs gt (be_extent w (bds_harmonic_add w ql ql qq ll)
    (bq_box_diff w tot err (an_swap w LS) qq))

/-- At an earlier depth the complementary test with the actual grid
    count succeeds on arbitrarily late squares. -/
theorem bsq_earlier (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (ij : IntrinsicSum Q i e j)
    (jl : Within Q e o j l) (fade : BOFades Q e o (BUCoeff Q e o A B h) l)
    (eight : BGbEight Q e m) (hp : CountPrime Q e o p) (ph : ¬ CountDvd Q e o p h)
    (hf : rc_count Q e o g) (fe : IntrinsicSum Q g e p)
    (fy : rpow_at Q e o g i q) (pv : rpow_at Q e o p j v)
    (grid : BUCount Q e o A B p N) (Nq : am_mul Q e o N q u) :
    ∀ c, rc_count Q e o c → ∃ r n, rc_count Q e o r ∧ ¬ SameRow Q r o ∧ Within Q e o c r ∧
      am_mul Q e o r r n ∧ BSqCheck Q e o m v u n
        (BODiv Q e o (BFsKeep Q o (fun x => ¬ BFsInside Q e o p x) G)) := by
  obtain ⟨_,_,_,_,scan,ce⟩ := id grid
  have hc := (count_read_counts w scan).2.1
  have hN := rc_succ hc ce
  obtain ⟨hv,_,_,_,hu,nu⟩ := bgb_live w hp hf fe pv fy hN (roc_live w hc ce) Nq
  have rate := bge_single w hA hB mask path ij hp ph hf fe pv fy hN grid Nq
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have ok := bfs_inside w hp.1
  have left := bfs_keep w data ok
  have right := bfs_keep w data (bfs_neg ok)
  obtain ⟨hm,nm⟩ := bgb_size w eight
  obtain ⟨d,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have hd := rc_succ (count_one w) two
  obtain ⟨g',hg',four⟩ := cd_mul w hd hd
  obtain ⟨k,hk,gm⟩ := cd_mul w hg' hm
  have nk := aq_live w gm (aq_live w four (ri_two_live w two) (ri_two_live w two)) nm
  obtain ⟨a,ha,ku⟩ := cd_mul w hk hu
  obtain ⟨b,hb,late⟩ := bsq_residual w (bo_repeat_data w left) (bo_repeat_data w right)
    (bo_repeat_data w data) (fun _ _ _ _ _ _ => bmo_loss_div w left right (bfs_add w data ok))
    hm hv hu two four gm ku nk rate
  intro c hC
  obtain ⟨t,bc⟩ := (an_group w).reversible.toProbeSum.total b c
  obtain ⟨r,n,hr,nr,tr,rr,small⟩ := bsq_windows w hA hB mask nh path ij jl fade
    a t ha (aq_live w ku nk nu) (count_add w hb hC bc)
  have br := within_trans w ⟨c,hC,bc⟩ tr
  exact ⟨r,n,hr,nr,within_trans w ⟨b,hb,an_swap w bc⟩ tr,rr,
    late n (count_mul w hr hr rr) (aq_live w rr nr nr)
      (within_trans w br (count_square_bound w hr rr)) small⟩

#print axioms bsq_residual
#print axioms bsq_earlier
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
