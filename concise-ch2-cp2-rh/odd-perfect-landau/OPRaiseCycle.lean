import OPRaiseCase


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


/-- The prime multiplier F=2E+1 cannot occur once the base is
    above the single threshold fixed before the two scans. -/
theorem op_raise_cycle {E F D' S P' : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (hE : CountPrime Q e o E) (hF : CountPrime Q e o F)
    (de : IntrinsicSum Q D' e E) (ee : IntrinsicSum Q E E S) (sf : IntrinsicSum Q S e F)
    (tp : rpow_at Q e o t D' P') (fp : Smaller Q e o F P')
    (dd : Within Q e o d D') (oe : ¬ CountDvd Q e o d E) :
    ∃ T, rc_count Q e o T ∧
      ∀ r k a h b p x n m j u, CountPrime Q e o r → Smaller Q e o T r →
        rpow_at Q e o r k a → DivisorRead Q e o a h b →
        CountPrime Q e o p → SameRow Q b p → rc_count Q e o x →
        IntrinsicSum Q x x n → IntrinsicSum Q p e n → am_mul Q e o F x m →
        DivisorRead Q e o m j u → am_mul Q e o F a u → (¬ CountDvd Q e o d m) → False := by
  have one := count_one w
  have hd := rc_succ one two
  have hs := count_add w hE.1 hE.1 ee
  have es : Within Q e o E S := ⟨E,hE.1,ee⟩
  have ef := within_trans w es ⟨e,one,sf⟩
  have ds := within_trans w dd (within_trans w ⟨e,one,de⟩ es)
  have df := within_trans w ds ⟨e,one,sf⟩
  obtain ⟨U,hU,ff⟩ := cd_mul w hF.1 hF.1
  obtain ⟨V,hV,uf⟩ := cd_mul w hU hF.1
  obtain ⟨L,vv⟩ := (an_group w).reversible.toProbeSum.total V V
  have hL := count_add w hV hV vv
  have nV := aq_live w uf (aq_live w ff hF.2.1 hF.2.1) hF.2.1
  have nL : ¬ SameRow Q L o := fun lo => nV (ro_proper w (roc_nonnegative w hV)
    (roc_nonnegative w hV) ((ag_rows w am_refl am_refl lo).mp vv)).1
  have fl := within_trans w (divisor_within w hF.1 nV ⟨U,hU,aq_comm w uf (cd_axis w hF.1)⟩)
    (show Within Q e o V L from ⟨V,hV,vv⟩)
  obtain ⟨T,_,lt,_⟩ := rpow_total w (cd_axis w hL) hF.1
  have ft := within_trans w fl (op_cap_envelope_exp w hL nL (rpow_one w (cd_axis w hL))
    lt ⟨S,hs,an_swap w sf⟩)
  refine ⟨T,op_period_power_count w hL lt,?_⟩
  intro r k a h b p x n m j u hr tr pow first hp bp hx xx pe tx base ta odd
  have fr := op_limit_strict w hF.1 hr.1 ft tr
  have rt : ¬ SameRow Q r F := fun eq => read_no_back w fr
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr eq⟩
  have rd : ¬ CountDvd Q e o r d := fun hit =>
    read_no_back w fr (within_trans w (divisor_within w hr.1 (roc_live w one two) hit) df)
  have pd : CountPrime Q e o d :=
    ⟨hd,roc_live w one two,fun eq => am_one_live w (rc_injective w two
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 eq),
      fun _ _ hx hy => factor_two w hx hy two⟩
  have dr := op_distinct_free w hr pd (fun eq => rd (cd_move w (cd_self w hr.1) am_refl eq))
  have miss : ¬ CountDvd Q e o r E := fun hit =>
    read_no_back w fr (within_trans w (divisor_within w hr.1 hE.2.1 hit) ef)
  have fm : CountDvd Q e o F m := ⟨x,hx,tx⟩
  obtain ⟨q,y,v,i,z,H,B,N,c,s,J,hq,qf,len,full,yv,scan,rh,fb,rz,hy',yy,read,sa⟩ :=
    op_raise_split w two three hE hF de ee sf tp fp hr dr rt miss pow ta base odd fm
  rcases len with small|large
  · exact op_raise_case w two three hF hE de dd oe ef hr rd pow first hp bp hx xx pe tx base.1 odd
      hq qf (rpow_move w full am_refl small am_refl) yv scan rh fb rz hy' yy read sa
      ff uf vv hL fl lt tr fr
  have of' : ¬ CountDvd Q e o d F := fun hit => odd (cd_trans w hit fm)
  have self : Within Q e o F F := ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩
  exact op_raise_case w two three hF hF sf ds of' self hr rd pow first hp bp hx xx pe tx base.1 odd
    hq qf (rpow_move w full am_refl large am_refl) yv scan rh fb rz hy' yy read sa
    ff uf vv hL fl lt tr fr

#print axioms op_raise_cycle
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
