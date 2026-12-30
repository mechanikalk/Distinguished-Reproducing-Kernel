import OPProduct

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

/-- Split the given norm itself. The second alternative produces both
    factors of the given point and a prime return gap at most x. -/
theorem op_dichotomy (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e b) (xi : IntrinsicSum Q x i z) :
    CountPrime Q e o b ∨
      ∃ p q g h, CountPrime Q e o p ∧ Within Q e o p x ∧ rc_count Q e o q ∧
        (¬ SameRow Q q e) ∧ am_mul Q e o p q b ∧
        Gaussian Q e o i g ∧ Gaussian Q e o i h ∧ NormAt Q e o g p ∧ NormAt Q e o h q ∧
        am_mul Q e o g h z ∧ (¬ CountPrime Q e o b) := by
  have ha := count_mul w hx hx xx
  have nb := roc_live w ha ae
  have na : ¬ SameRow Q a o := fun ao => ((am_zero w xx).mp ao).elim nx nx
  have ub : ¬ SameRow Q b e := fun be => na
    (rc_injective w ae ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 be)
  rcases count_split w (rc_succ ha ae) nb ub with prime|⟨r,s,hr,hs,rs,ur,us⟩
  · exact .inl prime
  right
  have takePrime : ∀ u, rc_count Q e o u → (¬ SameRow Q u e) →
      CountDvd Q e o u b → Within Q e o u x →
      ∃ p, CountPrime Q e o p ∧ Within Q e o p x ∧ CountDvd Q e o p b := by
    intro u hu ne div bound
    have nu : ¬ SameRow Q u o := by
      obtain ⟨_,_,prod⟩ := div
      exact fun uo => nb ((am_zero w prod).mpr (.inl uo))
    obtain ⟨p,hp,pu⟩ := count_prime_factor w hu nu ne
    exact ⟨p,hp,within_trans w (divisor_within w hp.1 nu pu) bound,cd_trans w pu div⟩
  obtain ⟨p,hp,px,pb⟩ := (op_small w hx nx xx ae hr hs rs).elim
    (takePrime r hr ur ⟨s,hs,rs⟩)
    (takePrime s hs us ⟨r,hr,aq_comm w rs (cd_axis w hs)⟩)
  obtain ⟨g,hg,⟨h,hh,gh⟩,gp⟩ := ((op_divisors w hi hx xx ae xi).1 p hp.1).2.2.mp pb
  obtain ⟨q,hq,cq⟩ := gaussian_norm w hi hh
  have pq := norm_mul w gp hq gh (op_line w hi hx xx ae xi).2.1
  have uq : ¬ SameRow Q q e := by
    intro qe
    have bp := am_congr w pq (am_one_right w (cd_axis w hp.1)) am_refl qe
    obtain ⟨d,hd,pd⟩ := within_trans w px (count_square_bound w hx xx)
    exact read_no_back w ⟨e,count_one w,am_one_live w,ae⟩
      ⟨d,hd,(ag_rows w (am_rev bp) am_refl am_refl).mp pd⟩
  exact ⟨p,q,g,h,hp,px,cq,uq,pq,hg,hh,gp,hq,gh,
    fun prime => (op_sieve w hx nx xx ae).mp prime p hp px pb⟩

#print axioms op_dichotomy
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
