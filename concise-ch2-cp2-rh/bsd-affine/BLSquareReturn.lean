import BLPrime
import BLFold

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop}

/-- Restricting the return to divisors changes no reading. At all
    other indices the spacing test would have given a blank. -/
theorem bl_square_return (w : rw_marked Q e o f M D P) (coeff : BOData Q e o G)
    (ret : BLReturn Q e o F G) (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (read : BODiv Q e o (fun m t => BLTerm Q e o F G m n t) n u) :
    SameRow Q u n := by
  refine ret n u hn nn ?_
  refine read (BOScan Q e o (fun m t => BLTerm Q e o F G m n t) o)
    (fun _ _ => bo_start) ?_
  intro i j a b hi prev ij step
  have hj := rc_succ hi ij
  have nj := roc_live w hi ij
  rcases step with ⟨_,x,hit,ax⟩|⟨miss,ab⟩
  · exact bo_next hi prev ij (.inl ⟨cd_zero w hj am_refl,x,hit,ax⟩)
  obtain ⟨y,gy⟩ := coeff.1 j hj nj
  have ry := am_star_axis w (whole_real w (coeff.2.1 j y hj nj gy))
  have blank : BLTerm Q e o F G j n o :=
    ⟨y,o,gy,.inr ⟨miss,am_refl⟩,am_zero_right w ry⟩
  exact bo_next hi prev ij (.inl ⟨cd_zero w hj am_refl,o,blank,(rc_add_zero w am_refl).mpr ab⟩)

/-- Read a single return column at the successive powers 1, p, p².
    They contribute F(p²), G(p) F(p), G(p²) in that order. -/
theorem bl_square (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (unit : F e e) (coeff : BOData Q e o G) (ret : BLReturn Q e o F G)
    (hp : CountPrime Q e o p) (pp : am_mul Q e o p p d)
    (fp : F p x) (gp : G p y) (fd : F d u) (gd : G d v)
    (yx : am_mul Q e o y x t) (ut : IntrinsicSum Q u t s) : IntrinsicSum Q s v d := by
  have hd := count_mul w hp.1 hp.1 pp
  have nd := aq_live w pp hp.2.1 hp.2.1
  have rp := cd_axis w hp.1
  have he := count_one w
  obtain ⟨a,ga⟩ := coeff.1 e he (am_one_live w)
  have ae := bl_one w data unit coeff ret ga
  have start : BLTerm Q e o F G e d u :=
    ⟨a,u,ga,.inl ⟨d,hd,am_one_left,fd⟩,am_move w am_one_left (am_rev ae) am_refl am_refl⟩
  have mid : BLTerm Q e o F G p d t := ⟨y,x,gp,.inl ⟨p,hp.1,pp,fp⟩,yx⟩
  have rv := am_star_axis w (whole_real w (coeff.2.1 d v hd nd gd))
  have last : BLTerm Q e o F G d d v :=
    ⟨v,e,gd,.inl ⟨e,he,am_one_right w (cd_axis w hd),unit⟩,am_one_right w rv⟩
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have initial : BODiv Q e o (fun m t => BLTerm Q e o F G m d t) e u :=
    bo_next (rc_null am_refl) (bo_start am_refl am_refl) (zero e).1
      (.inl ⟨cd_self w he,u,start,(zero u).1⟩)
  have col := bl_cols w data coeff hd nd
  obtain ⟨b,first⟩ := (bo_repeat_data w col).1 p hp.1 hp.2.1
  obtain ⟨c,full⟩ := (bo_repeat_data w col).1 d hd nd
  have ub := bv_power w col hp (rpow_zero rp) (am_one_right w rp) initial mid first
  have bc := bv_power w col hp (rpow_one w rp) pp first last full
  have cd := bl_square_return w coeff ret hd nd full
  exact (ag_rows w ((an_group w).single ub ut) am_refl cd).mp bc

#print axioms bl_square_return
#print axioms bl_square
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
