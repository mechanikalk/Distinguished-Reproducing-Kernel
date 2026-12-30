import OPSiftAfter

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

/-- Five differs from three and misses the unit class modulo three. -/
theorem op_quin_class_five {F : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F) :
    (¬ SameRow Q F t) ∧ ¬ CongruentCount Q e o t F e := by
  have one := count_one w
  have ht := count_prime_three w two three
  have tf : Smaller Q e o t F :=
    ⟨d,rc_succ one two,roc_live w one two,az_rotate w four two five⟩
  refine ⟨fun eq => read_no_back w tf ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr eq⟩,?_⟩
  intro fe
  have tl := residue_gap_dvd w ht.1 (rc_succ ht.1 four) (an_swap w five) (residue_symm fe)
  obtain ⟨j,hj,tj⟩ := cd_diff w ht.1 one (cd_self w ht.1) tl four
  exact ht.2.2.1 (factor_one w ht.1 hj tj).1

/-- In a square with reading 3F·p^k, the donor of three has even
    exponent. Its length-three reading exceeds three. A prime
    in class one modulo three enters F or is p itself. -/
theorem op_quin_class_source {F U : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (hf : rc_count Q e o F) (ft : ¬ CountDvd Q e o t F)
    (tf : am_mul Q e o t F U) (hp : CountPrime Q e o p) (pt : ¬ SameRow Q p t)
    (pow : rpow_at Q e o p k a) (base : DivisorRead Q e o m c v)
    (hy : rc_count Q e o y) (yy : am_mul Q e o y y m) (sa : am_mul Q e o U a v) :
    (∃ r, CountPrime Q e o r ∧ CountDvd Q e o r F ∧ CongruentCount Q e o t r e) ∨
      CongruentCount Q e o t p e := by
  have ht := count_prime_three w two three
  have ha := op_period_power_count w hp.1 pow
  obtain ⟨i,hi,fa⟩ := cd_mul w hf ha
  obtain ⟨q,j,r,h,b,hq,_,_,tj,full,read,tb⟩ :=
    op_donor w base ht ⟨i,hi,op_reassociate w tf fa sa⟩
  have ny : ¬ SameRow Q y o := fun yo => base.1 ((am_zero w yy).mpr (.inl yo))
  obtain ⟨n,tn⟩ := tally_exists w (hit_weight w q) hy ny
  have hn := tally_output w (hit_weight w q) tn
  obtain ⟨g,_,dn⟩ := cd_mul w (rc_succ (count_one w) two) hn
  have gj := tally_unique w (hit_weight w q) (tally_product w tn tn yy ((ri_double w two).mp dn)) tj
  have dj : CountDvd Q e o d j := ⟨n,hn,am_move w dn am_refl am_refl gj⟩
  obtain ⟨l,jl⟩ := (an_group w).reversible.toProbeSum.total j e
  obtain ⟨unit,tl⟩ := op_donor_three_class w two three hq full read dj jl tb
  obtain ⟨x,hx,qq⟩ := cd_mul w hq.1 hq.1
  have square := rpow_succ (rpow_one w (cd_axis w hq.1)) two qq
  obtain ⟨u,s,scan,_,hs,_⟩ := divisor_read_exists w hx (aq_live w qq hq.2.1 hq.2.1)
  obtain ⟨z,w',qz,qw,we⟩ := op_square_terms w two hq square scan am_refl
  have sv := op_donor_return w base hq tj full read (op_length_dvd w hq square scan full read three jl tl)
  obtain ⟨b',hb',ta⟩ := cd_mul w ht.1 ha
  obtain ⟨d',gd⟩ := count_gcd w hs hf
  rcases hs_row_cases w d' e with unit'|other
  · right
    obtain ⟨a',_,bs⟩ := cd_mul w hb' hs
    have bf := op_reassociate w (aq_comm w tf (cd_axis w hf)) ta sa
    have be := am_move w (am_one_right w (cd_axis w hb')) am_refl (am_rev unit') am_refl
    have sb := gd.2.2.2 s b' a' v b' hs hb' bs (aq_comm w bf (cd_axis w hb')) be
      ⟨b',hb',aq_comm w bs (cd_axis w hs)⟩ sv
    refine (op_triple_class w two three hp hq.1 qz qw we ?_).resolve_left pt
    apply (cd_decide w hp.1 hs).resolve_right
    intro miss
    have free := op_distinct_free w ht hp (fun eq => pt (am_rev eq))
    have st := (op_base_hits w hp pow ht.1 free (aq_comm w ta (cd_axis w ha)) hs).mp ⟨sb,miss⟩
    have ts := (op_third_residue w two three hq.1 qz qw we).mpr unit
    have qd := am_move w qw am_refl am_refl (rc_injective w we three (cd_antisymm w st ts))
    have ze := (factor_two w hq.1 (rc_succ hq.1 qz) two qd).resolve_left hq.2.2.1
    exact hq.2.1 (rc_injective w qz ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 ze)
  have nd : ¬ SameRow Q d' o := by
    obtain ⟨x',_,dx⟩ := gd.2.1
    exact fun eq => roc_live w (count_mul w hq.1 (rc_succ hq.1 qz) qw) we
      ((am_zero w dx).mpr (.inl eq))
  obtain ⟨r',hr',rd⟩ := count_prime_factor w gd.1 nd other
  have rf := cd_trans w rd gd.2.2.1
  exact .inl ⟨r',hr',rf,(op_triple_class w two three hr' hq.1 qz qw we
    (cd_trans w rd gd.2.1)).resolve_left (fun eq => ft (cd_move w rf eq am_refl))⟩

#print axioms op_quin_class_five
#print axioms op_quin_class_source
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
