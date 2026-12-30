import OPNestMotion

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

/-- If the square reading of S is p^h then h divides every
    return length of p modulo S. Splitting h at an earlier positive
    return would give two factors at least S+1, yet the reading
    is smaller than (S+1)². -/
theorem op_span_order {S R L : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hS : CountPrime Q e o S) (hp : CountPrime Q e o p)
    (ss : am_mul Q e o S S R) (scan : DivisorRead Q e o R i b)
    (ph : rpow_at Q e o p h b) (pl : rpow_at Q e o p L u)
    (ue : CongruentCount Q e o S u e) : CountDvd Q e o h L := by
  have law := an_group w
  have zero := law.reversible.toProbeSum.zero (ra_origin w)
  have sq := rpow_succ (rpow_one w (cd_axis w hS.1)) two ss
  obtain ⟨z,g,se,sz,ge⟩ := op_square_terms w two hS sq scan am_refl
  have hz := rc_succ hS.1 se
  have be := residue_symm (residue_add_multiple w (count_one w) hS.1 hS.2.1 hz sz (an_swap w ge))
  have nh : ¬ SameRow Q h o := by
    intro ho
    have eq := rpow_congr w ph (rpow_zero (cd_axis w hp.1)) am_refl ho
    exact aq_live w sz hS.2.1 (roc_live w hS.1 se) (rc_injective w ge (zero e).1 eq)
  obtain ⟨a,_,zz⟩ := cd_mul w hz hz
  have gz := ad_right w law se sz am_one_left zz
  have ba : Smaller Q e o b a := ⟨S,hS.1,hS.2.1,bezout_translate w (an_swap w se) ge gz⟩
  have low {j x : X} (px : rpow_at Q e o p j x) (nj : ¬ SameRow Q j o)
      (xe : CongruentCount Q e o S x e) : Within Q e o z x := by
    obtain ⟨v,hv,ve⟩ := (rc_cases hp.1).resolve_left hp.2.1
    have nv : ¬ SameRow Q v o := fun vo => hp.2.2.1 (am_rev ((rc_add_zero w vo).mp (an_swap w ve)))
    have ep : Smaller Q e o e p := ⟨v,hv,nv,an_swap w ve⟩
    have oj : Smaller Q e o o j := ⟨j,rpow_count px,nj,(zero j).1⟩
    obtain ⟨k,hk,nk,ek⟩ := op_pow_rise w hp.1 ep (rpow_zero (cd_axis w hp.1)) px oj
    have sk := residue_gap_dvd w hS.1 hk ek (residue_symm xe)
    exact (op_shift w (an_swap w se) ek).mpr (divisor_within w hS.1 nk sk)
  refine op_orbit_extend w (rpow_count ph) nh (fun j => ∀ x, rpow_at Q e o p j x →
    CongruentCount Q e o S x e → CountDvd Q e o h j) ?_ ?_ (rpow_count pl) u pl ue
  · intro j _ jh x px xe
    rcases hs_row_cases w j o with jo|nj
    · exact cd_zero w (rpow_count ph) jo
    obtain ⟨k,hk,nk,jk⟩ := jh
    obtain ⟨y,_,py,_⟩ := rpow_total w (cd_axis w hp.1) hk
    have xy := (rpow_add_iff w px py jk).mp ph
    have by' := residue_mul_right w hS.1 hS.2.1 xe (op_period_power_count w hp.1 py) xy am_one_left
    have ye := residue_trans w hS.1 (residue_symm by') be
    exact (read_no_back w ba (op_mul_limits w (op_period_power_count w hp.1 px) hz
      (low px nj xe) (low py nk ye) zz xy)).elim
  intro j k hj jh old y py ye
  obtain ⟨x,_,px,_⟩ := rpow_total w (cd_axis w hp.1) hj
  have bx := (rpow_add_iff w ph px (an_swap w jh)).mp py
  have yx := residue_mul_right w hS.1 hS.2.1 be (op_period_power_count w hp.1 px) bx am_one_left
  exact cd_add w (old x px (residue_trans w hS.1 (residue_symm yx) ye)) (cd_self w (rpow_count ph)) jh

#print axioms op_span_order
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
