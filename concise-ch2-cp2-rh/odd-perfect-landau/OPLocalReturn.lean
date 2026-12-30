import OPReturnOrder

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z A W : X}

/-- A divisor of a power of p is itself a power of p. After removing
    all its copies of p, no other prime can divide the remainder. -/
theorem op_local_factor (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k A) (hW : rc_count Q e o W) (WA : CountDvd Q e o W A) :
    ∃ t, rpow_at Q e o p t W := by
  have nA := (tally_input w ((multiplicity_power w hp pow p).1 am_refl)).2
  have nW : ¬ SameRow Q W o := by
    obtain ⟨_,_,mul⟩ := WA
    exact fun wo => nA ((am_zero w mul).mpr (.inl wo))
  obtain ⟨t,d,m,_,pt,hm,nm,dm,free⟩ := op_strip w hp hW nW
  have me : SameRow Q m e := by
    apply (hs_row_cases w m e).resolve_right
    intro ne
    obtain ⟨q,hq,qm⟩ := count_prime_factor w hm nm ne
    have pq : ¬ SameRow Q p q := fun eq => free (cd_move w qm (am_rev eq) am_refl)
    have hd := (tally_input w ((multiplicity_power w hp pt p).1 am_refl)).1
    have mW : CountDvd Q e o m W := ⟨d,hd,aq_comm w dm (cd_axis w hm)⟩
    have qA := cd_trans w qm (cd_trans w mW WA)
    exact (multiplicity_support w hq ((multiplicity_power w hp pow q).2 pq)).mp qA am_refl
  have Wd := am_congr w dm (am_one_right w (ad_axis w dm)) am_refl me
  exact ⟨t,rpow_move w pt am_refl am_refl (am_rev Wd)⟩

/-- Every power of p returns at the same exponent j as p modulo a.
    Each step multiplies the previous return by the same p^j. -/
theorem op_local_iterate (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o)
    (pj : rpow_at Q e o p j z) (ze : CongruentCount Q e o a z e)
    (pt : rpow_at Q e o p t W) :
    ∃ V, rc_count Q e o V ∧ rpow_at Q e o W j V ∧ CongruentCount Q e o a V e := by
  have hz := (residue_counts w ha ze).1
  refine rpow_induct pt (fun _ x => ∃ y, rc_count Q e o y ∧ rpow_at Q e o x j y ∧
    CongruentCount Q e o a y e) ?_ ?_
  · intro _ _ _ xe
    exact ⟨e,count_one w,rpow_move w (rpow_unit w (rpow_count pj)) (am_rev xe) am_refl am_refl,
      residue_refl w (count_one w) ha na⟩
  rintro _ _ _ _ _ ⟨y,hy,xy,ye⟩ _ px
  obtain ⟨v,hv,zy⟩ := cd_mul w hz hy
  exact ⟨v,hv,(rpow_product w px pj xy).mpr zy,residue_mul w ha na ze ye zy am_one_left⟩

/-- A local divisor reading which divides p^k inherits the return of p
    at length k+1 whenever the full local power divides σ(p^k). -/
theorem op_local_cycle (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k A) (base : DivisorRead Q e o m l v) (vA : CountDvd Q e o v A)
    (power : DivisorRead Q e o A c s) (ms : CountDvd Q e o m s)
    (kj : IntrinsicSum Q k e j) (hr : CountPrime Q e o r) (rm : CountDvd Q e o r m)
    (th : CountMultiplicity Q e o r m h) (ph : rpow_at Q e o r h a)
    (hb : rc_count Q e o b) (rb : am_mul Q e o r b a) :
    ∃ u W V x i, rc_count Q e o u ∧ (¬ CountDvd Q e o r u) ∧ am_mul Q e o r u x ∧
      IntrinsicSum Q e x W ∧ DivisorRead Q e o a i W ∧ rc_count Q e o W ∧
      rc_count Q e o V ∧ rpow_at Q e o W j V ∧ CongruentCount Q e o a V e := by
  obtain ⟨ha,na⟩ := tally_input w ((multiplicity_power w hr ph r).1 am_refl)
  obtain ⟨i,W,scan,_,hW,_⟩ := divisor_read_exists w ha na
  have WA := op_donor_return w base hr th ph scan (cd_self w hW)
  obtain ⟨t,pt⟩ := op_local_factor w hp pow hW (cd_trans w WA vA)
  have am := (multiplicity_power_test w hr th ph).mpr
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩
  obtain ⟨hA,_,hs⟩ := count_read_counts w power.2
  obtain ⟨d,hd,de⟩ := (rc_cases hp.1).resolve_left hp.2.1
  obtain ⟨z,_,pA⟩ := cd_mul w hp.1 hA
  obtain ⟨y,_,ds⟩ := cd_mul w hd hs
  have ye := op_geometric w hp pow power de pA ds
  obtain ⟨v,hv,av⟩ := cd_trans w (cd_trans w am ms) ⟨d,hd,aq_comm w ds (cd_axis w hs)⟩
  have ze := residue_symm (residue_add_multiple w (count_one w) ha na hv av (an_swap w ye))
  obtain ⟨V,hV,Wj,Ve⟩ := op_local_iterate w ha na (rpow_succ pow kj pA) ze pt
  obtain ⟨g,hg,ge⟩ := (rc_cases (rpow_count ph)).resolve_left ((multiplicity_support w hr th).mp rm)
  obtain ⟨q,_,rq,_⟩ := rpow_total w (cd_axis w hr.1) hg
  have qb := (am_cancel w hr.2.1 ((rpow_step w rq ge).mp ph) rb).mpr am_refl
  have rg := rpow_move w rq am_refl am_refl qb
  have nb : ¬ SameRow Q b o := fun bo => na ((am_zero w rb).mpr (.inr bo))
  obtain ⟨n,u,prev,_,hu,_⟩ := divisor_read_exists w hb nb
  have unit := (readings_unit w).1
  have free : ¬ CountDvd Q e o r e := by
    rintro ⟨v,hv,rv⟩
    exact hr.2.2.1 (factor_one w hr.1 hv rv).1
  have miss := (op_chain_product w hr rg free (am_one_right w (cd_axis w hb)) prev unit prev).1
  obtain ⟨x,ru,xe⟩ := op_recurrence w hr ph free (am_one_right w (cd_axis w ha)) rb unit prev scan
  exact ⟨u,W,V,x,i,hu,miss,ru,an_swap w xe,scan,hW,hV,Wj,Ve⟩

/-- When the two scans read σ(m) = p^k and σ(p^k) = 2m, the
    reading W at a full power a of r in m returns to one modulo a
    at k+1. The preceding scan supplies the factor u in W = 1+r·u. -/
theorem op_local_return (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k A) (base : DivisorRead Q e o m l A)
    (power : DivisorRead Q e o A c s) (mm : IntrinsicSum Q m m s)
    (kj : IntrinsicSum Q k e j) (hr : CountPrime Q e o r) (rm : CountDvd Q e o r m)
    (th : CountMultiplicity Q e o r m h) (ph : rpow_at Q e o r h a)
    (hb : rc_count Q e o b) (rb : am_mul Q e o r b a) :
    ∃ u W V x i, rc_count Q e o u ∧ (¬ CountDvd Q e o r u) ∧ am_mul Q e o r u x ∧
      IntrinsicSum Q e x W ∧ DivisorRead Q e o a i W ∧ rc_count Q e o W ∧
      rc_count Q e o V ∧ rpow_at Q e o W j V ∧ CongruentCount Q e o a V e := by
  have hm := (count_read_counts w base.2).1
  have hA := (count_read_counts w base.2).2.2
  exact op_local_cycle w hp pow base (cd_self w hA) power
    (cd_add w (cd_self w hm) (cd_self w hm) mm) kj hr rm th ph hb rb

#print axioms op_local_factor
#print axioms op_local_iterate
#print axioms op_local_cycle
#print axioms op_local_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
