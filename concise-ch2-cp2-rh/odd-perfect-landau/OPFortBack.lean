import OPFortBackSpecial

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f f' a b c d g h i j k l m n p q r s t u v x y z : X}

/-- When m is seven times the reading of A and reads 14A,
    its exceptional block is thirteen. The complementary square
    is divisible by seven and reads exactly A. -/
theorem op_fort_split {F S D' : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (seven : IntrinsicSum Q t l S) (fourteen : IntrinsicSum Q S S D')
    (hp : CountPrime Q e o p) (odd : ¬ CountDvd Q e o d p)
    (pow : rpow_at Q e o p k a) (oa : ¬ CountDvd Q e o d a)
    (first : DivisorRead Q e o a h b) (base : DivisorRead Q e o m j u)
    (om : ¬ CountDvd Q e o d m) (free : ¬ CountDvd Q e o p m)
    (tb : am_mul Q e o S b m) (sa : am_mul Q e o D' a u) :
    ∃ P' r y c v, IntrinsicSum Q P' e D' ∧ CountPrime Q e o P' ∧ am_mul Q e o P' r m ∧
      rc_count Q e o y ∧ am_mul Q e o y y r ∧ DivisorRead Q e o r c v ∧
      SameRow Q v a ∧ CountDvd Q e o S r := by
  have one := count_one w
  have hd := rc_succ one two
  have nd := roc_live w one two
  have ht := op_seven_prime w two three four seven
  have pd : CountPrime Q e o d :=
    ⟨hd,nd,fun de => am_one_live w (rc_injective w two
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 de),
      fun _ _ hx hy => factor_two w hx hy two⟩
  have ha := op_period_power_count w hp.1 pow
  have tm : CountDvd Q e o S m := ⟨b,(count_read_counts w first.2).2.2,tb⟩
  have ot : ¬ CountDvd Q e o d S := fun dt => om (cd_trans w dt tm)
  have pt : ¬ CountDvd Q e o p S := fun hit => free (cd_trans w hit tm)
  have pD : ¬ CountDvd Q e o p d :=
    op_distinct_free w pd hp (fun dp => odd (cd_move w (cd_self w hd) am_refl dp))
  have dt := (ri_double w two).mpr fourteen
  have ps : ¬ CountDvd Q e o p D' := fun hit => pt ((count_euclid w hp hd ht.1 dt hit).resolve_left pD)
  obtain ⟨n,hn,ta⟩ := cd_mul w ht.1 ha
  have dn := op_reassociate w dt ta sa
  have on' : ¬ CountDvd Q e o d n := fun hit => oa ((count_euclid w pd ht.1 ha ta hit).resolve_left ot)
  have once : ¬ CountDvd Q e o l u := fun lu =>
    on' (op_unscale w nd hd (op_four w two three four) dn lu)
  obtain ⟨s,i,z,r,y,h',g,c,v,b',hs,_,oi,sl,_,_,sz,zr,miss,hy,yy,scan,rest,hb,db,_⟩ :=
    op_shape w two three four base om ⟨n,hn,dn⟩ once
  obtain ⟨hr,_,hv⟩ := count_read_counts w rest.2
  have hz := op_period_power_count w hs.1 sz
  have or' : ¬ CountDvd Q e o d r := fun dr => om (cd_trans w dr ⟨z,hz,aq_comm w zr (cd_axis w hr)⟩)
  have ov := (op_square_read w two rest or').mpr ⟨y,hy,yy⟩
  have gv := (op_chain_product w hs sz miss zr scan rest base).2
  have gu : CountDvd Q e o g u := ⟨v,hv,gv⟩
  obtain ⟨n',_,bv⟩ := cd_mul w hb hv
  have eq := (am_cancel w nd (op_reassociate w db bv gv) dn).mpr am_refl
  have vn : CountDvd Q e o v n :=
    ⟨b',hb,am_move w (aq_comm w bv (cd_axis w hv)) am_refl am_refl eq⟩
  obtain ⟨back,sr⟩ := op_fort_back w two three four five seven pd hp pt pow first ta tb
    rest or' ov vn hs sl sz zr
  obtain ⟨se,zs,gd⟩ := op_fort_back_special w two three four five seven fourteen pd hp odd
    pow ps sa hs sl oi sz scan gu back
  have ns := aq_live w dt nd ht.2.1
  exact ⟨s,r,y,c,v,se,hs,am_move w zr zs am_refl am_refl,hy,yy,rest,
    (am_cancel w ns (am_move w gv gd am_refl am_refl) sa).mpr am_refl,sr⟩

#print axioms op_fort_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
