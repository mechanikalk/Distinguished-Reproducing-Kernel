import OPHexSpecial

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

/-- If m is three times the reading at a power A of p,
    and m reads 6A, its unique exceptional block is five.
    Removing this block leaves a square with reading A. -/
theorem op_hex_split {F S : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (six : IntrinsicSum Q t t S)
    (hp : CountPrime Q e o p) (odd : ¬ CountDvd Q e o d p)
    (pow : rpow_at Q e o p k a) (oa : ¬ CountDvd Q e o d a)
    (first : DivisorRead Q e o a h b) (base : DivisorRead Q e o m j u)
    (om : ¬ CountDvd Q e o d m) (free : ¬ CountDvd Q e o p m)
    (tb : am_mul Q e o t b m) (sa : am_mul Q e o S a u) :
    ∃ r y c v, am_mul Q e o F r m ∧ rc_count Q e o y ∧ am_mul Q e o y y r ∧
      DivisorRead Q e o r c v ∧ SameRow Q v a := by
  have one := count_one w
  have hd := rc_succ one two
  have nd := roc_live w one two
  have ht := count_prime_three w two three
  have pd : CountPrime Q e o d :=
    ⟨hd,nd,fun de => am_one_live w (rc_injective w two
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 de),
      fun _ _ hx hy => factor_two w hx hy two⟩
  have ha := op_period_power_count w hp.1 pow
  have tm : CountDvd Q e o t m := ⟨b,(count_read_counts w first.2).2.2,tb⟩
  have ot : ¬ CountDvd Q e o d t := fun dt => om (cd_trans w dt tm)
  have pt : ¬ CountDvd Q e o p t := fun hit => free (cd_trans w hit tm)
  have pD : ¬ CountDvd Q e o p d :=
    op_distinct_free w pd hp (fun dp => odd (cd_move w (cd_self w hd) am_refl dp))
  have dt := (ri_double w two).mpr six
  have ps : ¬ CountDvd Q e o p S := fun hit => pt ((count_euclid w hp hd ht.1 dt hit).resolve_left pD)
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
  obtain ⟨fs,st⟩ := op_hex_lower w two three four five hs sl
  have back := op_hex_return w two three pd hp pt pow first ta tb rest or' ov vn hs st sz zr
  obtain ⟨_,_,zf,gs⟩ := op_hex_special w two three four five six pd hp odd pow ps sa hs fs oi sz scan gu back
  have ns := aq_live w dt nd ht.2.1
  exact ⟨r,y,c,v,am_move w zr zf am_refl am_refl,hy,yy,rest,
    (am_cancel w ns (am_move w gv gs am_refl am_refl) sa).mpr am_refl⟩

#print axioms op_hex_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
