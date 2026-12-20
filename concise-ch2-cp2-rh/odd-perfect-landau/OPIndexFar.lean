import OPLiftIndex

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

/-- Even a hit of multiplicity two at the only index below the prime
    can miss the unit index, at inputs above any prescribed bound. -/
theorem op_index_far (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e g)
    (hm : rc_count Q e o m) :
    ∃ h x a b p q v i z c s, rc_count Q e o h ∧ IntrinsicSum Q h h x ∧ Smaller Q e o m x ∧
      am_mul Q e o x x a ∧ IntrinsicSum Q a e b ∧ (¬ CountPrime Q e o b) ∧
      CountPrime Q e o p ∧ Smaller Q e o x p ∧ am_mul Q e o p p q ∧
      rc_count Q e o v ∧ am_mul Q e o p v b ∧ Smaller Q e o v p ∧ (¬ SameRow Q v e) ∧
      IntrinsicSum Q b d i ∧ am_mul Q e o i h z ∧ am_mul Q e o z z c ∧
      IntrinsicSum Q c e s ∧ CountMultiplicity Q e o p s d ∧
      OPLiftHit Q e o d h p q v ∧ (¬ OPLiftHit Q e o d h p q e) ∧
      ∀ y, rc_count Q e o y → Smaller Q e o y p →
        (OPLiftHit Q e o d h p q y ↔ SameRow Q y v) := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨x,a,b,p,v,hx,mx,⟨h,hh,dh⟩,xx,ae,hp,xp,pl,hv,pv,_,test⟩ :=
    op_five_far w two three four five hm
  have dbl := (ri_double w two).mp dh
  have ne := op_five_nonunit w two three four five hx xx ae pl pv
  have comp : ¬ CountPrime Q e o b := fun prime => ne (test.mp prime)
  obtain ⟨k,hk,nk,mk⟩ := id mx
  have nx : ¬ SameRow Q x o := fun xo => nk
    (ro_proper w (roc_nonnegative w hm) (roc_nonnegative w hk)
      ((ag_rows w am_refl am_refl xo).mp mk)).2
  obtain ⟨q,_,pp⟩ := cd_mul w hp.1 hp.1
  obtain ⟨vp,hit,only,prime⟩ := op_lift_index w two hp pp hh dbl nx xp xx ae hv pv
  have hb := rc_succ (count_mul w hx hx xx) ae
  obtain ⟨i,bd⟩ := plus b d
  obtain ⟨z,hz,ih⟩ := cd_mul w (count_add w hb (rc_succ (count_one w) two) bd) hh
  obtain ⟨c,_,zz⟩ := cd_mul w hz hz
  obtain ⟨s,ce⟩ := plus c e
  obtain ⟨r,_,bb⟩ := cd_mul w hb hb
  obtain ⟨u,_,h2⟩ := cd_mul w hh hh
  obtain ⟨n,ue⟩ := plus u e
  obtain ⟨_,_,_,all,_⟩ := op_lift_complete w two hh dbl xx ae bd bb ih zz ce h2 ue
  have nv : ¬ SameRow Q v o := fun vo => roc_live w (count_mul w hx hx xx) ae
    ((am_zero w pv).mpr (.inr vo))
  obtain ⟨j,tj⟩ := tally_exists w (hit_weight w p) hv nv
  have free := (op_large w hx nx xx ae hp xp hv pv).2.1
  have jo := (hs_row_cases w j o).resolve_right
    (fun nj => free ((multiplicity_support w hp tj).mpr nj))
  have one := (multiplicity_power w hp (rpow_one w (cd_axis w hp.1)) p).1 am_refl
  have pb := tally_product w one tj pv ((rc_add_zero w jo).mpr am_refl)
  have twice := (all p hp ⟨v,hv,pv⟩).2 e d pb two
  exact ⟨h,x,a,b,p,q,v,i,z,c,s,hh,dbl,mx,xx,ae,comp,hp,xp,pp,hv,pv,vp,ne,bd,ih,zz,ce,
    twice,hit,fun first => comp (prime.mpr first),only⟩

#print axioms op_index_far
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
