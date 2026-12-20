import AbcParcelLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f c h d q v m p : X}

/-- Restrict the quotient comparison first to c and then to its
    prime p. Since p misses v, it tests exactly the degree d. -/
theorem abc_lift_share_dvd (w : rw_marked Q e o f M D P)
    (hc : rc_count Q e o c) (nc : ¬ SameRow Q c o)
    (cc : am_mul Q e o c c h) (hd : rc_count Q e o d)
    (_hq : rc_count Q e o q) (hv : rc_count Q e o v)
    (dv : am_mul Q e o d v m) (rel : CongruentCount Q e o h q m)
    (hp : CountPrime Q e o p) (pc : CountDvd Q e o p c)
    (pv : ¬ CountDvd Q e o p v) :
    CountDvd Q e o p q ↔ CountDvd Q e o p d := by
  have qm := crt_restrict w hp.1 hp.2.1 pc (crt_restrict w hc nc ⟨c,hc,cc⟩ rel)
  constructor
  · intro pq
    exact (count_euclid w hp hd hv dv (residue_dvd_transport w hp.1 qm pq)).resolve_right pv
  intro pd
  exact residue_dvd_transport w hp.1 (residue_symm qm) (cd_trans w pd ⟨v,hv,dv⟩)

/-- For a prime degree the only shared prime is the degree itself.
    A second copy would survive reduction modulo p² and divide v. -/
theorem abc_lift_share (w : rw_marked Q e o f M D P)
    (hc : rc_count Q e o c) (nc : ¬ SameRow Q c o)
    (cc : am_mul Q e o c c h) (hd : CountPrime Q e o d)
    (hq : rc_count Q e o q) (hv : rc_count Q e o v)
    (dv : am_mul Q e o d v m) (rel : CongruentCount Q e o h q m)
    (hp : CountPrime Q e o p) (pc : CountDvd Q e o p c)
    (pv : ¬ CountDvd Q e o p v) :
    (CountDvd Q e o p q ↔ SameRow Q p d) ∧
      ∀ u, am_mul Q e o p p u → ¬ CountDvd Q e o u q := by
  have test := abc_lift_share_dvd w hc nc cc hd.1 hq hv dv rel hp pc pv
  have eq : CountDvd Q e o p q ↔ SameRow Q p d :=
    ⟨fun pq => am_rev (abc_prime_equal w hd hp (test.mp pq)),
      fun pd => test.mpr (cd_move w (cd_self w hp.1) am_refl pd)⟩
  refine ⟨eq,?_⟩
  intro u pp uq
  have pd := eq.mp (cd_trans w ⟨p,hp.1,pp⟩ uq)
  have hu := count_mul w hp.1 hp.1 pp
  have qm := crt_restrict w hu (aq_live w pp hp.2.1 hp.2.1) (abc_dvd_product w pc pc pp cc) rel
  have um := residue_dvd_transport w hu qm uq
  exact pv (abc_dvd_cancel w hp.2.1 pp (am_move w dv (am_rev pd) am_refl am_refl) um hp.1)

#print axioms abc_lift_share_dvd
#print axioms abc_lift_share
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
