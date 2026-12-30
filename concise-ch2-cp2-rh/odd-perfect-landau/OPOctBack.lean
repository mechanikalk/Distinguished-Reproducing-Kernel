import OPOctBackSpecial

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

/-- The two complementary readings m = 9B and σ(m) = 18A
    force m = sR with R a square divisible by nine. Either s is
    five and R reads 3A, or s is seventeen and R reads A. -/
theorem op_oct_back {F N E : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (tt : am_mul Q e o t t N) (de : am_mul Q e o d N E)
    (hp : CountPrime Q e o p) (odd : ¬ CountDvd Q e o d p)
    (pow : rpow_at Q e o p k a) (oa : ¬ CountDvd Q e o d a)
    (first : DivisorRead Q e o a h b) (base : DivisorRead Q e o m j u)
    (om : ¬ CountDvd Q e o d m) (free : ¬ CountDvd Q e o p m)
    (nb : am_mul Q e o N b m) (ea : am_mul Q e o E a u) :
    ∃ s r y c v, CountPrime Q e o s ∧ am_mul Q e o s r m ∧ (¬ CountDvd Q e o s r) ∧
      rc_count Q e o y ∧ am_mul Q e o y y r ∧ CountDvd Q e o N r ∧
      DivisorRead Q e o r c v ∧
      ((SameRow Q s F ∧ am_mul Q e o t a v) ∨ (IntrinsicSum Q s e E ∧ SameRow Q v a)) := by
  have one := count_one w
  have hd := rc_succ one two
  have nd := roc_live w one two
  have ht := rc_succ hd three
  have hN := count_mul w ht ht tt
  have pd : CountPrime Q e o d :=
    ⟨hd,nd,fun de' => am_one_live w (rc_injective w two
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 de'),
      fun _ _ hx hy => factor_two w hx hy two⟩
  have ha := op_period_power_count w hp.1 pow
  have nm : CountDvd Q e o N m := ⟨b,(count_read_counts w first.2).2.2,nb⟩
  have onine : ¬ CountDvd Q e o d N := fun hit => om (cd_trans w hit nm)
  have pn : ¬ CountDvd Q e o p N := fun hit => free (cd_trans w hit nm)
  have pD : ¬ CountDvd Q e o p d :=
    op_distinct_free w pd hp (fun dp => odd (cd_move w (cd_self w hd) am_refl dp))
  have pe : ¬ CountDvd Q e o p E := fun hit => pn ((count_euclid w hp hd hN de hit).resolve_left pD)
  obtain ⟨n,hn,na⟩ := cd_mul w hN ha
  have dn := op_reassociate w de na ea
  have on' : ¬ CountDvd Q e o d n := fun hit => oa ((count_euclid w pd hN ha na hit).resolve_left onine)
  have once : ¬ CountDvd Q e o l u := fun lu =>
    on' (op_unscale w nd hd (op_four w two three four) dn lu)
  obtain ⟨s,i,z,r,y,h',g,c,v,q,hs,_,oi,sl,_,_,sz,zr,miss,hy,yy,scan,rest,hq,dq,_⟩ :=
    op_shape w two three four base om ⟨n,hn,dn⟩ once
  obtain ⟨hr,_,hv⟩ := count_read_counts w rest.2
  have hz := op_period_power_count w hs.1 sz
  have or' : ¬ CountDvd Q e o d r := fun dr => om (cd_trans w dr ⟨z,hz,aq_comm w zr (cd_axis w hr)⟩)
  have ov := (op_square_read w two rest or').mpr ⟨y,hy,yy⟩
  have gv := (op_chain_product w hs sz miss zr scan rest base).2
  have gu : CountDvd Q e o g u := ⟨v,hv,gv⟩
  obtain ⟨n',_,qv⟩ := cd_mul w hq hv
  have eq := (am_cancel w nd (op_reassociate w dq qv gv) dn).mpr am_refl
  have vn : CountDvd Q e o v n :=
    ⟨q,hq,am_move w (aq_comm w qv (cd_axis w hv)) am_refl am_refl eq⟩
  obtain ⟨back,nr⟩ := op_oct_return w two three four five tt pd hp pn pow first na nb
    rest or' ov vn hs sl sz zr
  obtain ⟨zs,se,ge⟩ := op_oct_special w two three four five tt de pd hp odd pow pe ea
    hs sl oi sz scan gu back
  exact ⟨s,r,y,c,v,hs,am_move w zr zs am_refl am_refl,miss,hy,yy,nr,rest,
    op_oct_cases w two three four five tt de hs se ge hq dq ha na (am_move w qv am_refl am_refl eq)⟩

#print axioms op_oct_back
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
