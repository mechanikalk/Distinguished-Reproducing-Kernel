import BSxShift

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

/-- One cutoff precedes the prime and all positive endpoints up
    to its cube. The discarded quadratic term is small throughout.
    For a balanced prime grid the entire change is small there. -/
theorem bsx_omit (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o) :
    ∃ b, rc_count Q e o b ∧ ∀ p g H q t,
      CountPrime Q e o p → ¬ CountDvd Q e o p h → Within Q e o b p →
      am_mul Q e o p h g → BORepeat Q e o (BUCoeff Q e o A B g) i H →
      am_mul Q e o p p q → am_mul Q e o q p t →
      ∃ N R a, BUCount Q e o A B p N ∧ IntrinsicSum Q e p R ∧ IntrinsicSum Q N a R ∧
        BUCoeff Q e o A B h p a ∧
        ∀ n x y z, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o n t →
          BOTotal Q e o G n x → BOTotal Q e o H n y → IntrinsicSum Q y z x →
          ∃ u v r s, BKAt Q e o G n p u ∧ BKAt Q e o G n q v ∧
            am_mul Q e o a u r ∧ am_mul Q e o p v s ∧ IntrinsicSum Q z s r ∧
            BEBox Q e o k e n s ∧
            (∀ c d, ¬ SameRow Q c o → Within Q e o b c → CountDivision Q e o p n c d →
              ∃ X' Y' Z' L', BOTotal Q e o G c X' ∧ am_mul Q e o p X' Y' ∧ am_mul Q e o a Y' Z' ∧
                IntrinsicSum Q z L' Z' ∧ BEBox Q e o k e n L') ∧
            (SameRow Q N R → BEBox Q e o k e n z) ∧
            (Within Q e o n q → Box Q e o a e → BEBox Q e o k e n z) ∧
            ∀ c d m l, rc_count Q e o c → Within Q e o b c →
              rc_count Q e o d → Box Q e o a d → am_mul Q e o d c m → Within Q e o m p →
              am_mul Q e o p c l → Within Q e o n l → BEBox Q e o k e n z := by
  have src := (bu_reading w hA hB mask).1
  have data := (bo_layer w src path).2
  have one := count_one w
  have grp := an_group w
  obtain ⟨j,two⟩ := grp.reversible.toProbeSum.total e e
  have hj := rc_succ one two
  have nj := ri_two_live w two
  obtain ⟨i₁,hi,jk⟩ := cd_mul w hj hk
  have firsts := bcv_first w hA hB mask nh path
  have ni := aq_live w jk nj nk
  obtain ⟨b₁,hb₁,all⟩ := bsx_stride w data firsts hi ni
  obtain ⟨b₂,hb₂,shift⟩ := bsx_shift w data firsts hi ni
  obtain ⟨b,hb,both⟩ := bb_middle_after w hb₁ hb₂
  refine ⟨b,hb,?_⟩
  intro p g H q t hp keep bp ph right pp qp
  obtain ⟨a,pa,ha,limit,out,rel⟩ := bmv_filter w hA hB mask path hp keep ph right
  obtain ⟨N,grid,hN,_⟩ := bu_count w hA hB hp
  obtain ⟨R,ep⟩ := grp.reversible.toProbeSum.total e p
  obtain ⟨a',pa',Na'⟩ := bu_prime w hp hN grid keep ep
  have same := src.2.2 p p a' a hp.1 hp.2.1 am_refl pa' pa
  have Na := (ag_rows w am_refl same am_refl).mp Na'
  refine ⟨N,R,a,grid,ep,Na,pa,?_⟩
  intro n x y z hn nn nt orig other yz
  obtain ⟨u,v,r,s,first,second,au,pv,zs⟩ :=
    bsx_change w data out hp ha rel pp hn nn orig other yz
  have hq := count_mul w hp.1 hp.1 pp
  have nq := aq_live w pp hp.2.1 hp.2.1
  obtain ⟨D,_,sq⟩ := cd_mul w hn hn
  obtain ⟨S',ks,_⟩ := am_total w (cd_axis w hi) s
  have small : BEBox Q e o i₁ e n s :=
    ⟨S',D,D,ks,sq,am_one_left,all q p t n v p p q s S' D hq nq hp.1 (both p bp).1 qp hn nt
      second hp.1 (be_self w hp.1) pp (bo_inside w) pv ks sq⟩
  have hs := whole_mul w (.inl hp.1) ((bk_at_data w data hn).2.1 q v hq nq second) pv
  have hz := bpo_diff w (bo_signed w (bo_sum_data w data) orig)
    (bo_signed w (bo_sum_data w out) other) (an_swap w yz)
  have je := am_one_right w (cd_axis w hj)
  have change : ∀ c d m l, rc_count Q e o c → Within Q e o b c →
      rc_count Q e o d → Box Q e o a d → am_mul Q e o d c m → Within Q e o m p →
      am_mul Q e o p c l → Within Q e o n l → BEBox Q e o k e n z := by
    intro c d m l hc bc hd cover dc mp pc nl
    obtain ⟨Y',kr,_⟩ := am_total w (cd_axis w hi) r
    have short : BEBox Q e o i₁ e n r :=
      ⟨Y',D,D,kr,sq,am_one_left,all p c l n u a d m r Y' D hp.1 hp.2.1 hc (both c bc).1 pc hn nl
        first hd cover dc mp au kr sq⟩
    exact be_reduce w hj nj hk one hn hz jk je (be_diff w hi one one short small zs two)
  refine ⟨u,v,r,s,first,second,au,pv,zs,
    be_reduce w hj nj hk one hn hs jk je (be_more w hn (be_pos w hj nj) small),?_,?_,?_,change⟩
  · intro c d nc bc div
    obtain ⟨X',Y',Z',L',total,px,ay,rl,hz',tiny⟩ :=
      shift c p d n a u r nc (both c bc).2.1 hp hn div ha limit first au
    obtain ⟨T',sl⟩ := grp.reversible.toProbeSum.total s L'
    have zt := az_rotate w zs sl rl
    exact ⟨X',Y',Z',T',total,px,ay,zt,
      be_reduce w hj nj hk one hn (bpo_diff w hz' hz (an_swap w zt)) jk je
        (be_add w hi one one small tiny sl two)⟩
  · intro NR
    have zero := (grp.reversible.toProbeSum.zero (ra_origin w) N).1
    have ao := grp.cancel Na (an_swap w zero) (am_rev NR)
    have pq := divisor_within w hp.1 nq ⟨p,hp.1,pp⟩
    exact change q o o t hq (within_trans w bp pq) (rc_null am_refl)
      (bo_box w (am_rev ao) (be_self w (rc_null am_refl))) am_zero_left
      ⟨p,hp.1,(grp.reversible.toProbeSum.zero (ra_origin w) p).1⟩
      (aq_comm w qp (cd_axis w hp.1)) nt
  exact fun np cover => change p e p q hp.1 bp one cover am_one_left (bo_inside w) pp np

#print axioms bsx_omit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
