import OPSweep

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

/-- Split the reading at n = p*m by whether the hit itself is a multiple
    of p. The remainder is the bottom reading of the same chains. -/
theorem op_recurrence (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k d) (free : ¬ CountDvd Q e o p a)
    (da : am_mul Q e o d a n) (pm : am_mul Q e o p m n)
    (bottom : DivisorRead Q e o a h b) (prev : DivisorRead Q e o m j u)
    (read : DivisorRead Q e o n c s) :
    ∃ r, am_mul Q e o p u r ∧ IntrinsicSum Q r b s := by
  obtain ⟨i,r,l,v,high,low,rv⟩ := op_partition w (U := CountDvd Q e o p)
    (fun _ => cd_decide w hp.1) read.2
  have vb := op_bottom w hp pow free da read.1 bottom low
  exact ⟨r,op_multiples w hp pm read.1 prev high,(ag_rows w am_refl vb am_refl).mp rv⟩

/-- The scans at p^k*m and at p^k have the same recurrence. Comparing
    them forces the factor of the sum contributed by the whole p-chain. -/
theorem op_chain_product (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k d) (free : ¬ CountDvd Q e o p m)
    (dm : am_mul Q e o d m n) (power : DivisorRead Q e o d h b)
    (base : DivisorRead Q e o m j u) (read : DivisorRead Q e o n c s) :
    (¬ CountDvd Q e o p b) ∧ am_mul Q e o b u s := by
  have hm := (count_read_counts w base.2).1
  have unit := (readings_unit w).1
  have pe : ¬ CountDvd Q e o p e := by
    rintro ⟨v,hv,pv⟩
    exact hp.2.2.1 (factor_one w hp.1 hv pv).1
  refine rpow_induct pow (fun _ x => ∀ n h b c s, am_mul Q e o x m n →
    DivisorRead Q e o x h b → DivisorRead Q e o n c s →
      (¬ CountDvd Q e o p b) ∧ am_mul Q e o b u s) ?_ ?_ n h b c s dm power read
  · intro _ x _ xe y _ a _ v xy first last
    have ae := (divisor_read_unique w first unit xe).2
    have ym := am_congr w xy am_one_left xe am_refl
    have vu := (divisor_read_unique w last base ym).2
    exact ⟨fun pa => pe (cd_move w pa am_refl ae),
      am_move w am_one_left (am_rev ae) am_refl (am_rev vu)⟩
  intro k l x y px ih kl py z _ a _ v yz first last
  have hx := (tally_input w ((multiplicity_power w hp px p).1 am_refl)).1
  have nx : ¬ SameRow Q x o := fun xo => first.1 ((am_zero w py).mpr (.inr xo))
  obtain ⟨t,ht,xm⟩ := cd_mul w hx hm
  have nt : ¬ SameRow Q t o := fun to' => ((am_zero w xm).mp to').elim nx base.1
  obtain ⟨g,pg,_⟩ := am_total w (cd_axis w hp.1) t
  have pt := am_move w pg am_refl am_refl (am_rev (am_assoc w py xm yz pg))
  obtain ⟨c',i,rx,_,hi,_⟩ := divisor_read_exists w hx nx
  obtain ⟨j',f',rt,_,_,_⟩ := divisor_read_exists w ht nt
  have prod := (ih t c' i j' f' xm rx rt).2
  have pl := rpow_succ px kl py
  obtain ⟨r,pi,re⟩ := op_recurrence w hp pl pe (am_one_right w (ad_axis w yz)) py unit rx first
  obtain ⟨s',pf,su⟩ := op_recurrence w hp pl free yz pt base rt last
  refine ⟨fun pa => pe (cd_diff w hp.1 (count_one w) ⟨i,hi,pi⟩ pa re),?_⟩
  obtain ⟨v',av,_⟩ := am_total w (cd_axis w (count_read_counts w first.2).2.2) u
  have sum := ad_right w (an_group w) re (am_compose w pi prod pf) am_one_left av
  exact am_move w av am_refl am_refl ((an_group w).single sum su)

/-- At a perfect endpoint the entire measured prime power divides the
    sum of divisors of its complementary factor. -/
theorem op_force (w : rw_marked Q e o f M D P) (read : DivisorRead Q e o n c s)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p) :
    ∃ k d m h b j u, CountMultiplicity Q e o p n k ∧ rpow_at Q e o p k d ∧
      am_mul Q e o d m n ∧ (¬ CountDvd Q e o p m) ∧
      DivisorRead Q e o d h b ∧ DivisorRead Q e o m j u ∧
      (¬ CountDvd Q e o p b) ∧ am_mul Q e o b u s ∧ CountDvd Q e o d u := by
  obtain ⟨k,d,m,tk,pow,hm,nm,dm,free⟩ := op_strip w hp (count_read_counts w read.2).1 read.1
  have hd := (tally_input w ((multiplicity_power w hp pow p).1 am_refl)).1
  have nd : ¬ SameRow Q d o := fun h => read.1 ((am_zero w dm).mpr (.inl h))
  obtain ⟨h,b,power,_,hb,_⟩ := divisor_read_exists w hd nd
  obtain ⟨j,u,base,_,hu,_⟩ := divisor_read_exists w hm nm
  obtain ⟨nb,bu⟩ := op_chain_product w hp pow free dm power base read
  have dn : CountDvd Q e o d n := ⟨m,hm,dm⟩
  exact ⟨k,d,m,h,b,j,u,tk,pow,dm,free,power,base,nb,bu,
    op_power_cancel w hp pow hb hu nb bu (cd_add w dn dn perfect)⟩

#print axioms op_recurrence
#print axioms op_chain_product
#print axioms op_force
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
