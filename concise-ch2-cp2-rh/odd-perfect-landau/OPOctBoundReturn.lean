import OPOctLength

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

/-- At triple length the reading contains 3b. The predecessor
    of p contains three as well, so the return holds modulo 9b. -/
theorem op_oct_triple_return {N L : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (tt : am_mul Q e o t t N)
    (hp : CountPrime Q e o p) (pt : CongruentCount Q e o t p e)
    (pow : rpow_at Q e o p k a) (first : DivisorRead Q e o a h b)
    (nb : am_mul Q e o N b m) (ke : IntrinsicSum Q k e L) (tl : am_mul Q e o t L j) :
    ∃ z x, rpow_at Q e o p j z ∧ IntrinsicSum Q e x z ∧ CountDvd Q e o m x := by
  have ht := (count_prime_three w two three).1
  obtain ⟨y,hy,tb⟩ := cd_mul w ht (count_read_counts w first.2).2.2
  obtain ⟨n,r,i,s,pr,ne,_,scan,ys⟩ := op_third_repeat w two three hp pt pow first ke tl tb
  obtain ⟨u,hu,ue⟩ := (rc_cases hp.1).resolve_left hp.2.1
  have tu := residue_gap_dvd w ht hu (an_swap w ue) (residue_symm pt)
  obtain ⟨hr,_,hs⟩ := count_read_counts w scan.2
  obtain ⟨z,_,pz⟩ := cd_mul w hp.1 hr
  obtain ⟨x,_,us⟩ := cd_mul w hu hs
  exact ⟨z,x,rpow_succ pr ne pz,an_swap w (op_geometric w hp pr scan ue pz us),
    op_pair_dvd w hy hs tu ys (op_reassociate w tt tb nb) us⟩

/-- Each odd square v in the complement whose reading divides
    the power is at most (3L)². Even (7L)² suffices for growth. -/
theorem op_oct_growth {F N L : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F) (tt : am_mul Q e o t t N)
    (hp : CountPrime Q e o p) (pt : CongruentCount Q e o t p e) (fp : Within Q e o F p)
    (pow : rpow_at Q e o p k a) (first : DivisorRead Q e o a h b)
    (nb : am_mul Q e o N b m) (om : ¬ CountDvd Q e o d m)
    (ke : IntrinsicSum Q k e L) (gg : am_mul Q e o F F g) (big : Within Q e o g L)
    (vm : CountDvd Q e o v m) (base : DivisorRead Q e o v c s)
    (sa : CountDvd Q e o s a) (hy : rc_count Q e o y) (yy : am_mul Q e o y y v)
    (vv : am_mul Q e o v v i) (pi : am_mul Q e o p i j) (lj : am_mul Q e o l j n) :
    Smaller Q e o n a := by
  have ht := count_prime_three w two three
  have hl := rc_succ ht.1 four
  have hL := rc_succ (rpow_count pow) ke
  obtain ⟨S,seven⟩ := (an_group w).reversible.toProbeSum.total t l
  obtain ⟨u,hu,tl⟩ := cd_mul w ht.1 hL
  obtain ⟨r,hr,sl⟩ := cd_mul w (count_add w ht.1 hl seven) hL
  obtain ⟨U,_,uu⟩ := cd_mul w hu hu
  obtain ⟨R,_,rr⟩ := cd_mul w hr hr
  obtain ⟨z,x,pz,ex,mx⟩ := op_oct_triple_return w two three tt hp pt pow first nb ke tl
  have ov : ¬ CountDvd Q e o d v := fun dv => om (cd_trans w dv vm)
  have vu := op_stair_square w two hp pow base sa ov hy yy pz ex (cd_trans w vm mx) uu
  have nu := aq_live w tl ht.2.1 (roc_live w (rpow_count pow) ke)
  have hv := count_mul w hy hy yy
  have ur := op_within_mul w hL ⟨l,hl,seven⟩ (aq_comm w tl (cd_axis w hL))
    (aq_comm w sl (cd_axis w hL))
  have bound := within_trans w (divisor_within w hv (aq_live w uu nu nu) vu)
    (op_mul_limits w hr hu ur ur uu rr)
  exact op_sept_growth w two three four five seven gg hp.1 fp pow ke big hv bound sl rr vv pi lj

#print axioms op_oct_triple_return
#print axioms op_oct_growth
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
