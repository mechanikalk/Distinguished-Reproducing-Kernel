import AbcFoldQuotient
import AbcFoldRoots

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f u g v n r x y z m s d q E : X}

/-- A prime shared by E and the old product must divide g because
    it divides y and misses both powered endpoints. Modulo this prime,
    uq and dx agree, forcing the prime into d. The unit reading of E
    at that modulus excludes this last possibility. -/
theorem abc_fold_fresh (w : rw_marked Q e o f M D P)
    (base : AbcPoint Q e o u g v n r) (out : AbcPoint Q e o x y z m s)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (ux : rpow_at Q e o u d x) (vz : rpow_at Q e o v d z)
    (hq : rc_count Q e o q) (hE : rc_count Q e o E)
    (dE : am_mul Q e o d E q) (gq : am_mul Q e o g q y)
    (unit : ∀ i, rc_count Q e o i → (¬ SameRow Q i o) →
      Within Q e o i d → CongruentCount Q e o i E e) :
    CountCoprime Q e o n E := by
  obtain ⟨hv,_,_,nn,_⟩ := abc_positive w base
  obtain ⟨hu,hg,_,ng,_,ug,⟨_,prod,last⟩,_⟩ := base
  obtain ⟨hx,hy,_,_,cop,xy,_⟩ := out
  intro a ha an' aE
  refine (hs_row_cases w a e).resolve_right ?_
  intro ne
  have na : ¬ SameRow Q a o := by
    obtain ⟨_,_,mul⟩ := an'
    exact fun ao => nn ((am_zero w mul).mpr (.inl ao))
  obtain ⟨p,hp,pa⟩ := count_prime_factor w ha na ne
  have pE := cd_trans w pa aE
  have pq : CountDvd Q e o p q := cd_trans w pE ⟨d,hd,aq_comm w dE (cd_axis w hE)⟩
  have py : CountDvd Q e o p y := cd_trans w pq ⟨g,hg,aq_comm w gq (cd_axis w hq)⟩
  have missX : ¬ CountDvd Q e o p x := fun px => hp.2.2.1 (cop p hp.1 px py)
  have missZ : ¬ CountDvd Q e o p z := fun pz =>
    hp.2.2.1 ((abc_support_coprime w hx hy xy cop).2 p hp.1 py pz)
  have hit := (abc_support_product w hu hg hv prod last hp).mp (cd_trans w pa an')
  have pg := (hit.resolve_left fun pu => missX (cd_trans w pu (abc_fold_divides w hu nd ux))).resolve_right
    fun pv => missZ (cd_trans w pv (abc_fold_divides w hv nd vz))
  obtain ⟨A,_,uq⟩ := cd_mul w hu hq
  obtain ⟨B,_,dx⟩ := cd_mul w hd hx
  have AB := abc_fold_quotient w hu hg ng ug ux vz xy hq gq uq dx hp.1 hp.2.1 pg
  have pB := residue_dvd_transport w hp.1 AB (cd_trans w pq ⟨u,hu,aq_comm w uq (cd_axis w hq)⟩)
  have pd := (count_euclid w hp hd hx dx pB).resolve_right missX
  have Ee := unit p hp.1 hp.2.1 (divisor_within w hp.1 nd pd)
  obtain ⟨k,hk,pk⟩ := residue_dvd_transport w hp.1 Ee pE
  exact hp.2.2.1 (factor_one w hp.1 hk pk).1

#print axioms abc_fold_fresh
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
