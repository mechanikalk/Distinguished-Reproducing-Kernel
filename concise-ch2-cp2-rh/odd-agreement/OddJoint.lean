import OddSwap
import OddMark
import OddRefine
import RHPrimeFive

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {g h U H V G A B C D I J K L R T W Y Z : X}

/-- A common parameter can only pass the odd test for a single norm row. -/
theorem odd_joint (w : rw_marked Q e o f M D₀ P)
    (rz : Aligned Q e z) (nz : ¬ SameRow Q z o)
    (ra : Aligned Q e a) (rb : Aligned Q e b) (rc : Aligned Q e c) (rd : Aligned Q e d)
    (ad : ¬ SameRow Q a d) (bc : ¬ SameRow Q b c)
    (rn : Aligned Q e n) (rm : Aligned Q e m)
    (left : OddComparison Q e o z a b c d n) (right : OddComparison Q e o z a b c d m) :
    SameRow Q n m := by
  have group := an_group w
  obtain ⟨_,ez⟩ := group.reversible.toProbeSum.total e z
  have first := (odd_comparison w rz nz ra rb rc rd ad bc rn ez).mp left
  have second := (odd_comparison w rz nz ra rb rc rd ad bc rm ez).mp right
  exact group.cancel (an_swap w first) (an_swap w second) am_refl

/-- Every admissible nonzero Gaussian mark has its own root for the
    entire odd comparison, without an irreducibility hypothesis. -/
theorem odd_root (w : rw_marked Q e o f M D₀ P)
    (hi : Turn Q e o i) (hq : Gaussian Q e o i q) (nq : ¬ SameRow Q q o)
    (qn : NormAt Q e o q n) :
    ∃ s c z, Aligned Q e s ∧ Casimir Q e o s c ∧ IntrinsicSum Q c e z ∧
      Aligned Q e z ∧ (¬ SameRow Q z o) ∧
      ∀ a b r t, Aligned Q e a → Aligned Q e b → Aligned Q e r → Aligned Q e t →
        (¬ SameRow Q a t) → (¬ SameRow Q b r) → OddComparison Q e o z a b r t n := by
  obtain ⟨_,_,_,_,qr,_⟩ := am_inverse w (gaussian_axis w hq) nq
  obtain ⟨_,qt,prod⟩ := id qn
  obtain ⟨s,c,z,d,_,cas,shift,ez,_,_,nd⟩ := prime_root w qt qr qn
  obtain ⟨_,qn',count⟩ := gaussian_norm w hi hq
  have eq := norm_unique w qn qn'
  have rn := am_closed w prod (am_star_axis w (am_star_rev w qt))
  have rz := az_diff_axis w am_unit (az_diff_axis w rn (am_null w) nd) ez
  have nz : ¬ SameRow Q z o := by
    intro zo
    have ed := (rc_add_zero w zo).mp ez
    have ne := (ag_rows w eq (am_rev ed) am_refl).mp nd
    exact roc_live w count ne am_refl
  obtain ⟨_,_,_,_,st,mul,neg,twice,last⟩ := cas
  refine ⟨s,c,z,ad_axis w mul,⟨_,_,_,_,st,mul,neg,twice,last⟩,shift,rz,nz,?_⟩
  intro a b r t ra rb rr rt at' br
  exact (odd_comparison w rz nz ra rb rr rt at' br rn ez).mpr nd

/-- At one recovered unit and orientation, the mark two, of norm four,
    passes every odd repetition but fails the flux test for refinement.
    Two genuine prime norms give the comparison and reject simultaneous
    agreement at any nonzero shift. The prime of norm two also supplies
    a different shift, where the same composite fails the odd test. -/
def OddExample (Q : X → X → Prop) (e o : X) : Prop :=
  ∃ i q n p r m s c z S C Z, Turn Q e o i ∧
    IntrinsicSum Q e e q ∧ IntrinsicSum Q q q n ∧
    Gaussian Q e o i q ∧ (¬ SameRow Q q o) ∧ (¬ LatticeUnit Q e o i q) ∧
    (¬ PrimeEquation Q e o i q) ∧ NormAt Q e o q n ∧
    PrimeEquation Q e o i p ∧ NormAt Q e o p q ∧
    PrimeEquation Q e o i r ∧ NormAt Q e o r m ∧ (¬ SameRow Q q m) ∧
    Aligned Q e s ∧ Casimir Q e o s c ∧ IntrinsicSum Q c e z ∧
    Aligned Q e z ∧ (¬ SameRow Q z o) ∧ OddComparison Q e o z q q m m n ∧
    (¬ RefineFlux Q e o i q z) ∧
    Aligned Q e S ∧ Casimir Q e o S C ∧ IntrinsicSum Q C e Z ∧
    Aligned Q e Z ∧ (¬ SameRow Q Z o) ∧ OddComparison Q e o Z q q m m q ∧
    (¬ OddComparison Q e o Z q q m m n) ∧
    ∀ t, Aligned Q e t → (¬ SameRow Q t o) →
      OddComparison Q e o t q q m m q → ¬ OddComparison Q e o t q q m m m

theorem odd_example (w : rw_marked Q e o f M D₀ P) : OddExample Q e o := by
  obtain ⟨i,hi⟩ := turn_exists w
  obtain ⟨q,n,s,c,z,_,two,four,hq,nq,nu,composite,qn,rn,rs,cas,shift,rz,nz,ez,nd⟩ :=
    odd_mark w hi
  have group := an_group w
  obtain ⟨p,_,_,two',⟨_,pt,mp⟩,atom⟩ := first_atom w hi
  have pq : NormAt Q e o p q := ⟨_,pt,am_move w mp am_refl am_refl (group.single two' two)⟩
  obtain ⟨r,_,m,_,two'',_,double,five,rm,prime⟩ := prime_five w hi
  have aq := group.single two'' two
  have nn := (ag_rows w aq aq am_refl).mp double
  have qm : ¬ SameRow Q q m := by
    intro eq
    obtain ⟨_,three⟩ := group.reversible.toProbeSum.total q e
    exact roc_live w (rc_succ (count_one w) two) three
      (group.cancel (az_rotate w nn three five) (group.reversible.toProbeSum.zero group.origin q).2 (am_rev eq))
  have rq := gaussian_axis w hq
  have am := an_sum_axis w (an_sum_axis w rq rq nn) am_unit five
  have yes := (odd_comparison w rz nz rq rq am am qm qm rn ez).mpr nd
  obtain ⟨S,C,Z,rS,cas',shift',rZ,nZ,all⟩ := odd_root w hi atom.1 atom.2.1 pq
  have other := all q q m m rq rq am am qm qm
  refine ⟨i,q,n,p,r,m,s,c,z,S,C,Z,hi,two,four,hq,nq,nu,composite,qn,
    (prime_iff_atom w hi).mpr atom,pq,prime,rm,qm,rs,cas,shift,rz,nz,yes,
    fun test => composite ((odd_refine w hi hq nq nu rz nz).mpr test),
    rS,cas',shift',rZ,nZ,other,?_,?_⟩
  · intro both
    have eq := odd_joint w rZ nZ rq rq am am qm qm rq rn other both
    exact nq (group.cancel four (group.reversible.toProbeSum.zero group.origin q).2 (am_rev eq))
  · intro t rt nt left right
    exact qm (odd_joint w rt nt rq rq am am qm qm rq am left right)

#print axioms odd_joint
#print axioms odd_root
#print axioms OddExample
#print axioms odd_example
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
