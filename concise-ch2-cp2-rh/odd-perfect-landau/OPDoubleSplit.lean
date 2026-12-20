import OPDoubleSpecial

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

/-- Exactly one even factor in the reading at m identifies the
    exceptional power. With σ(m)=2p^k its exponent has to be one. -/
theorem op_double_split (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hp : CountPrime Q e o p) (odd : ¬ CountDvd Q e o d p)
    (pow : rpow_at Q e o p k a) (oa : ¬ CountDvd Q e o d a)
    (base : DivisorRead Q e o m j u) (om : ¬ CountDvd Q e o d m)
    (da : am_mul Q e o d a u) :
    ∃ s r y i b g c v, CountPrime Q e o s ∧ CongruentCount Q e o l s e ∧
      am_mul Q e o s r m ∧ rc_count Q e o y ∧ am_mul Q e o y y r ∧
      rpow_at Q e o p i b ∧ IntrinsicSum Q s e g ∧ am_mul Q e o d b g ∧
      CountDvd Q e o p g ∧ DivisorRead Q e o r c v ∧ CountDvd Q e o v a := by
  have hd := rc_succ (count_one w) two
  have nd := roc_live w (count_one w) two
  have ha := (tally_input w ((multiplicity_power w hp pow p).1 am_refl)).1
  have du : CountDvd Q e o d u := ⟨a,ha,da⟩
  have once : ¬ CountDvd Q e o l u := fun lu =>
    oa (op_unscale w nd hd (op_four w two three four) da lu)
  obtain ⟨s,x,z,r,y,h,g,c,v,b,hs,_,ox,sl,xl,_,sz,zr,free,hy,yy,scan,rest,hb,db,_⟩ :=
    op_shape w two three four base om du once
  have hv := (count_read_counts w rest.2).2.2
  have gv := (op_chain_product w hs sz free zr scan rest base).2
  have gu : CountDvd Q e o g u := ⟨v,hv,gv⟩
  have os : ¬ CountDvd Q e o d s := by
    have nz : ¬ SameRow Q x o := fun xo => ox (cd_zero w hd xo)
    have sd := (multiplicity_support w hs ((multiplicity_power w hs sz s).1 am_refl)).mpr nz
    exact fun ds => om (cd_trans w ds (cd_trans w sd ⟨r,count_mul w hy hy yy,zr⟩))
  have xe := op_double_special w two three four hs os xl sz scan hp odd pow
    ((ri_double w two).mp da) gu
  have zs := rpow_congr w sz (rpow_one w (cd_axis w hs.1)) am_refl xe
  have sr := am_move w zr zs am_refl am_refl
  obtain ⟨n,q,prime,_⟩ := divisor_read_exists w hs.1 hs.2.1
  have gq := (divisor_read_unique w scan prime zs).2
  have se := (ag_rows w am_refl am_refl (am_rev gq)).mp (divisor_prime w hs prime).2
  have ba := op_unscale w nd hb db da gu
  obtain ⟨i,pb⟩ := op_local_factor w hp pow hb ba
  have ni : ¬ SameRow Q i o := by
    intro io
    have be := rpow_congr w pb (rpow_zero (cd_axis w hp.1)) am_refl io
    have gd := am_congr w db (am_one_right w (cd_axis w hd)) am_refl be
    exact hs.2.2.1 (rc_injective w se two gd)
  have pg := cd_trans w ((multiplicity_support w hp
    ((multiplicity_power w hp pb p).1 am_refl)).mpr ni) ⟨d,hd,aq_comm w db (cd_axis w hb)⟩
  obtain ⟨w',_,bv⟩ := cd_mul w hb hv
  have dw := op_reassociate w db bv gv
  have wa := (am_cancel w nd dw da).mpr am_refl
  exact ⟨s,r,y,i,b,g,c,v,hs,sl,sr,hy,yy,pb,se,db,pg,rest,
    b,hb,am_move w (aq_comm w bv (cd_axis w hv)) am_refl am_refl wa⟩

#print axioms op_double_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
