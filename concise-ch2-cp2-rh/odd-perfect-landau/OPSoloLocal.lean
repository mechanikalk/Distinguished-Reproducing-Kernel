import OPLogPower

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

/-- On one residue class modulo the squarefree divisor q, the norm
    retains exactly c and the input retains the complementary factor. -/
theorem op_solo_local_pair (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (xx : am_mul Q e o x x b) (ae : IntrinsicSum Q b e n)
    (_hq : rc_count Q e o q) (nq : ¬ SameRow Q q o) (qn : CountDvd Q e o q n)
    (clean : OPClean Q e o q) (hc : CountPrime Q e o c) (cq : CountDvd Q e o c q) :
    ∃ z t, rc_count Q e o z ∧ Smaller Q e o z q ∧ rc_count Q e o t ∧
      (¬ SameRow Q t o) ∧ am_mul Q e o c t q ∧
      ∀ y i a, rc_count Q e o y → CongruentCount Q e o q y z →
        am_mul Q e o y y i → IntrinsicSum Q i e a →
        CountGCD Q e o a q c ∧ CountGCD Q e o y q t := by
  have cn := cd_trans w cq qn
  obtain ⟨t,ht,ct⟩ := cq
  have nt : ¬ SameRow Q t o := fun to' => nq ((am_zero w ct).mpr (.inr to'))
  have miss : ¬ CountDvd Q e o c t := by
    rintro ⟨j,hj,cj⟩
    obtain ⟨s,_,cc⟩ := cd_mul w hc.1 hc.1
    exact clean c s hc cc ⟨j,hj,am_compose w cc cj ct⟩
  have cop := op_image_coprime w hc.1 ((count_image_prime w hc.1 hc.2.1).mp hc) miss
  have tc := aq_comm w ct (cd_axis w ht)
  obtain ⟨z,hz,zq,_,_,test⟩ := count_crt w ht hc.1 nt hc.2.1 tc cop (rc_null am_refl) hx
  refine ⟨z,t,hz,zq,ht,nt,ct,?_⟩
  intro y i a hy yz yy ie
  obtain ⟨yo,yx⟩ := (test y).1.mpr yz
  have ty := residue_zero_dvd w ht yo
  have ca := op_fork_lift_norm w hc.1 hc.2.1 (residue_symm yx) xx ae yy ie cn
  have both : CountCoprime Q e o y a := by
    intro r hr ry ra
    obtain ⟨j,hj,rj⟩ := cd_diff w hr (count_one w) (cd_trans w ry ⟨y,hy,yy⟩) ra ie
    exact (factor_one w hr hj rj).1
  exact ⟨op_cofactor_gcd w (rc_succ (count_mul w hy hy yy) ie) hc.1 hc.2.1 ca ht ct
      (fun r hr ra rt => both r hr (cd_trans w rt ty) ra),
    op_cofactor_gcd w hy ht nt ty hc.1 tc
      (fun r hr ry rc => both r hr ry (cd_trans w rc ca))⟩

#print axioms op_solo_local_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
