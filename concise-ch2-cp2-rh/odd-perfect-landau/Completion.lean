import SplitWitness

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- The shared multiplier v is the entire gcd. Any additional
    common factor would supply a prime of both m and the power of p. -/
theorem op_ratio_gcd (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (hm : rc_count Q e o m)
    (free : ¬ CountDvd Q e o p m) (hr : rc_count Q e o r) (hv : rc_count Q e o v)
    (rv : am_mul Q e o r v m) (av : am_mul Q e o a v u) : CountGCD Q e o m u v := by
  have nm : ¬ SameRow Q m o := fun mo => free (cd_zero w hp.1 mo)
  have nv : ¬ SameRow Q v o := fun vo => nm ((am_zero w rv).mpr (.inr vo))
  have ha := (tally_input w ((multiplicity_power w hp pow p).1 am_refl)).1
  refine op_cofactor_gcd w hm hv nv ⟨r,hr,aq_comm w rv (cd_axis w hv)⟩
    ha (aq_comm w av (cd_axis w hv)) ?_
  intro c hc cm ca
  apply (hs_row_cases w c e).resolve_right
  intro ne
  have nc : ¬ SameRow Q c o := by
    obtain ⟨_,_,prod⟩ := cm
    exact fun co => nm ((am_zero w prod).mpr (.inl co))
  obtain ⟨q,hq,qc⟩ := count_prime_factor w hc nc ne
  have pq : ¬ SameRow Q p q := fun eq => free (cd_move w (cd_trans w qc cm) (am_rev eq) am_refl)
  have miss := (multiplicity_power w hp pow q).2 pq
  exact (multiplicity_support w hq miss).mp (cd_trans w qc ca) am_refl

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- The final hit of the divisor scan leaves a scaled gap g.
    Compare the two expansions of p·z. Cancelling (p−1)·z
    forces the same gap to satisfy p·g + v = z. -/
theorem op_ratio_gap (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (power : DivisorRead Q e o a h b)
    (hu : rc_count Q e o u) (hv : rc_count Q e o v)
    (av : am_mul Q e o a v u) (bv : am_mul Q e o b v z) :
    ∃ g, rc_count Q e o g ∧ IntrinsicSum Q u g z ∧
      ∃ x, am_mul Q e o p g x ∧ IntrinsicSum Q x v z := by
  have law := an_group w
  obtain ⟨ha,_,hb⟩ := count_read_counts w power.2
  obtain ⟨c,d,t,_,prev,_,hit⟩ := (count_read_cases power.2).resolve_left
    (fun start => power.1 start.1)
  have ta : IntrinsicSum Q t a b := by
    rcases hit with ⟨_,_,ta⟩|⟨miss,_⟩
    · exact ta
    exact (miss (cd_self w ha)).elim
  obtain ⟨g,hg,tv⟩ := cd_mul w (count_read_counts w prev).2.2 hv
  have ug := ad_right w law (an_swap w ta) av tv bv
  obtain ⟨m,hm,me⟩ := (rc_cases hp.1).resolve_left hp.2.1
  obtain ⟨r,hr,mb⟩ := cd_mul w hm hb
  obtain ⟨l,_,pa⟩ := cd_mul w hp.1 ha
  have re := op_geometric w hp pow power me pa mb
  obtain ⟨i,_,rv⟩ := cd_mul w hr hv
  obtain ⟨j,_,pu⟩ := cd_mul w hp.1 hu
  have iv := ad_right w law re rv am_one_left (am_compose w pa av pu)
  obtain ⟨x,_,pg⟩ := cd_mul w hp.1 hg
  obtain ⟨y,_,pz⟩ := cd_mul w hp.1 (count_mul w hb hv bv)
  have iz := ad_right w law me (op_reassociate w mb bv rv) am_one_left pz
  have jx := ag_distrib w ug pu pg pz
  obtain ⟨n,vx⟩ := law.reversible.toProbeSum.total v x
  have nz := law.cancel (az_rotate w iv vx jx) iz am_refl
  exact ⟨g,hg,ug,x,pg,(ag_rows w am_refl am_refl nz).mp (an_swap w vx)⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- If u = a*v and the same total is both u+g and p*g+v, then
    multiplying the prime power reading by v gives that total.
    Both products agree after scaling by the predecessor of p. -/
theorem op_ratio_test (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (power : DivisorRead Q e o a h b)
    (hu : rc_count Q e o u) (hv : rc_count Q e o v) (av : am_mul Q e o a v u)
    (hg : rc_count Q e o g) (ug : IntrinsicSum Q u g z)
    (pg : am_mul Q e o p g x) (xv : IntrinsicSum Q x v z) :
    am_mul Q e o b v z := by
  have law := an_group w
  obtain ⟨m,hm,me⟩ := (rc_cases hp.1).resolve_left hp.2.1
  have nm : ¬ SameRow Q m o := fun mo =>
    hp.2.2.1 (am_rev ((rc_add_zero w mo).mp (an_swap w me)))
  obtain ⟨ha,_,hb⟩ := count_read_counts w power.2
  obtain ⟨c,_,pa⟩ := cd_mul w hp.1 ha
  obtain ⟨d,_,mb⟩ := cd_mul w hm hb
  obtain ⟨r,_,pu⟩ := cd_mul w hp.1 hu
  obtain ⟨y,hy,bv⟩ := cd_mul w hb hv
  obtain ⟨s,_,my⟩ := cd_mul w hm hy
  have sv := ad_right w law (op_geometric w hp pow power me pa mb)
    (am_compose w mb bv my) am_one_left (am_compose w pa av pu)
  obtain ⟨i,_,mu⟩ := cd_mul w hm hu
  obtain ⟨j,_,mg⟩ := cd_mul w hm hg
  obtain ⟨l,_,mz⟩ := cd_mul w hm (count_add w hu hg ug)
  have iu := ad_right w law me mu am_one_left pu
  have jg := ad_right w law me mg am_one_left pg
  obtain ⟨t,jv⟩ := law.reversible.toProbeSum.total j v
  have tu := law.cancel (az_rotate w (an_swap w jg) jv xv) (an_swap w ug) am_refl
  have lv := bezout_translate w ((ag_rows w am_refl am_refl tu).mp jv)
    (ag_distrib w ug mu mg mz) iu
  have sl := law.cancel (an_swap w sv) (an_swap w lv) am_refl
  exact am_move w bv am_refl am_refl ((am_cancel w nm my mz).mpr sl)

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Reconstruct an entire missing power from the remaining scan.
    Its sum is eliminated using the gap. The reverse proof requires
    no divisibility test on the complete endpoint. -/
theorem op_completion (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (pow : rpow_at Q e o p k a)
    (base : DivisorRead Q e o m j u) (am : am_mul Q e o a m n)
    (read : DivisorRead Q e o n c s) (mm : IntrinsicSum Q m m z)
    (free : ¬ CountDvd Q e o p z) :
    IntrinsicSum Q n n s ↔
      ∃ v g x, CountGCD Q e o z u v ∧ am_mul Q e o a v u ∧
        rc_count Q e o g ∧ IntrinsicSum Q u g z ∧ am_mul Q e o p g x ∧
        IntrinsicSum Q x v z := by
  have hm := (count_read_counts w base.2).1
  have hu := (count_read_counts w base.2).2.2
  have hz := count_add w hm hm mm
  have law := an_group w
  have fm : ¬ CountDvd Q e o p m := fun pm => free (cd_add w pm pm mm)
  obtain ⟨ha,na⟩ := tally_input w ((multiplicity_power w hp pow p).1 am_refl)
  obtain ⟨h,b,power,_,hb,_⟩ := divisor_read_exists w ha na
  obtain ⟨nb,bu⟩ := op_chain_product w hp pow fm am power base read
  obtain ⟨l,_,az⟩ := cd_mul w ha hz
  have nn := ag_distrib w mm am am az
  constructor
  · intro perfect
    have target := am_move w az am_refl am_refl (law.single nn perfect)
    obtain ⟨v,hv,av⟩ := op_power_cancel w hp pow hb hu nb bu ⟨z,hz,target⟩
    obtain ⟨r,_,br⟩ := cd_mul w hb hv
    have ra := am_compose w br (aq_comm w av (cd_axis w hv)) bu
    have rz := (am_cancel w na (aq_comm w ra (cd_axis w ha)) target).mpr am_refl
    have bv := am_move w br am_refl am_refl rz
    obtain ⟨g,hg,ug,x,pg,xv⟩ := op_ratio_gap w hp pow power hu hv av bv
    exact ⟨v,g,x,op_ratio_gcd w hp pow hz free hb hv bv av,av,hg,ug,pg,xv⟩
  rintro ⟨v,g,x,gcd,av,hg,ug,pg,xv⟩
  have bv := op_ratio_test w hp pow power hu gcd.1 av hg ug pg xv
  have bl := op_reassociate w bv (aq_comm w av (cd_axis w gcd.1)) (aq_comm w az (cd_axis w hz))
  exact (ag_rows w am_refl am_refl (am_congr w bl bu am_refl am_refl)).mp nn

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- The complement alone determines the common divisor of twice the
    input and its divisor sum, the remaining factor of the sum and
    the resulting candidate endpoint. All three are unique up to rows. -/
theorem op_reduced (w : rw_marked Q e o f M D P) (base : DivisorRead Q e o m j u)
    (mm : IntrinsicSum Q m m z) :
    ∃ v a n, CountGCD Q e o z u v ∧ rc_count Q e o a ∧ (¬ SameRow Q a o) ∧
      am_mul Q e o a v u ∧ am_mul Q e o a m n ∧
      ∀ w' b r, CountGCD Q e o z u w' → rc_count Q e o b →
        am_mul Q e o b w' u → am_mul Q e o b m r →
        SameRow Q w' v ∧ SameRow Q b a ∧ SameRow Q r n := by
  have hm := (count_read_counts w base.2).1
  have hu := (count_read_counts w base.2).2.2
  have nu := (divisor_prefix_live w hm base.2 base.1).2
  obtain ⟨v,gcd⟩ := count_gcd w (count_add w hm hm mm) hu
  obtain ⟨a,ha,va⟩ := gcd.2.2.1
  have nv : ¬ SameRow Q v o := fun vo => nu ((am_zero w va).mpr (.inl vo))
  have na : ¬ SameRow Q a o := fun ao => nu ((am_zero w va).mpr (.inr ao))
  obtain ⟨n,_,am⟩ := cd_mul w ha hm
  refine ⟨v,a,n,gcd,ha,na,aq_comm w va (cd_axis w ha),am,?_⟩
  intro w' b r other _ bw bm
  have wv := count_gcd_unique w other gcd
  have vb := am_move w (aq_comm w bw (cd_axis w other.1)) wv am_refl am_refl
  have ba := (am_cancel w nv vb va).mpr am_refl
  exact ⟨wv,ba,am_congr w bm am ba am_refl⟩

end

#print axioms op_ratio_gcd
#print axioms op_ratio_gap
#print axioms op_ratio_test
#print axioms op_completion
#print axioms op_reduced
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
