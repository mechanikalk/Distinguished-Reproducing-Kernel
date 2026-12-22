import AbcDirectFresh

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d m n p q r s x y z i j u v : X}
variable {D' X' Y Z M' S Q' : X}

/-- Agreement at consecutive exponents puts b times the lower
    power of a in the prime image. Since p misses a, it must divide b. -/
theorem abc_direct_consecutive (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b) (sum : IntrinsicSum Q a b c)
    (hp : CountPrime Q e o p) (pa : ¬ CountDvd Q e o p a)
    (ij : IntrinsicSum Q i e j)
    (ai : rpow_at Q e o a i u) (ci : rpow_at Q e o c i v)
    (aj : rpow_at Q e o a j x) (cj : rpow_at Q e o c j z)
    (uv : CongruentCount Q e o p u v) (xz : CongruentCount Q e o p x z) :
    CongruentCount Q e o p a c := by
  have hc := count_add w ha hb sum
  have hu := abc_power_count w ha ai
  have hv := abc_power_count w hc ci
  obtain ⟨t,ht,bu⟩ := cd_mul w hb hu
  obtain ⟨k,_,cu⟩ := cd_mul w hc hu
  have xt := ad_right w (an_group w) sum ((rpow_step w ai ij).mp aj) bu cu
  have kz := residue_mul_right w hp.1 hp.2.1 uv hc (aq_comm w cu (cd_axis w hu))
    (aq_comm w ((rpow_step w ci ij).mp cj) (cd_axis w hv))
  have pt := residue_gap_dvd w hp.1 ht xt (residue_trans w hp.1 xz (residue_symm kz))
  exact (abc_support_gap w ha hb sum hp).mp ((count_euclid w hp hb hu bu pt).resolve_right
    fun pu => pa (abc_prime_of_power w hp ha ai pu))

/-- For distinct prime degrees, Bézout gives consecutive multiples.
    A prime shared by the two quotients identifies the endpoint
    powers at both multiples, contradicting separation at degree one. -/
theorem abc_direct_apart (w : rw_marked Q e o f M D P)
    (base : AbcPoint Q e o a b c n r) (out : AbcPoint Q e o x y z m s)
    (out' : AbcPoint Q e o X' Y Z M' S)
    (hd : CountPrime Q e o d) (he' : CountPrime Q e o D')
    (ne : ¬ SameRow Q d D') (db : ¬ CountDvd Q e o d b)
    (ax : rpow_at Q e o a d x) (cz : rpow_at Q e o c d z)
    (aX : rpow_at Q e o a D' X') (cZ : rpow_at Q e o c D' Z)
    (hq : rc_count Q e o q) (hQ : rc_count Q e o Q')
    (bq : am_mul Q e o b q y) (bQ : am_mul Q e o b Q' Y) :
    CountCoprime Q e o q Q' := by
  have cop := abc_direct_fresh w base out hd db ax cz hq bq
  intro g hg gq gQ
  refine (hs_row_cases w g e).resolve_right ?_
  intro ge
  have ng : ¬ SameRow Q g o := by
    obtain ⟨_,_,gt⟩ := gq
    exact fun go => out.2.2.2.1 ((am_zero w bq).mpr (.inr ((am_zero w gt).mpr (.inl go))))
  obtain ⟨p,hp,pg⟩ := count_prime_factor w hg ng ge
  obtain ⟨pa,_,xz,apart,_⟩ := abc_direct_witness w base out hq bq cop hp (cd_trans w pg gq)
  have pY : CountDvd Q e o p Y := cd_trans w (cd_trans w pg gQ)
    ⟨b,base.2.1,aq_comm w bQ (cd_axis w hQ)⟩
  have XZ := (abc_support_gap w out'.1 out'.2.1 out'.2.2.2.2.2.1 hp).mp pY
  have degrees : CountCoprime Q e o d D' := by
    rintro t ht ⟨k,hk,tk⟩ tD
    rcases hd.2.2.2 t k ht hk tk with te|ke
    · exact te
    have td := am_congr w (am_one_right w (cd_axis w ht)) tk am_refl (am_rev ke)
    exact (ne (am_rev (abc_prime_equal w he' hd (cd_move w tD td am_refl)))).elim
  obtain ⟨k,l,I,J,hk,hl,dk,Dl,gap⟩ := (count_coprime_bezout w hd.1 he'.1).mp degrees
  obtain ⟨U,_,xk,_⟩ := rpow_total w (cd_axis w out.1) hk
  obtain ⟨V,_,zk,_⟩ := rpow_total w (cd_axis w (abc_positive w out).1) hk
  obtain ⟨A,_,Xl,_⟩ := rpow_total w (cd_axis w out'.1) hl
  obtain ⟨C,_,Zl,_⟩ := rpow_total w (cd_axis w (abc_positive w out').1) hl
  have aI := abc_power_iterate w ax xk dk
  have cI := abc_power_iterate w cz zk dk
  have aJ := abc_power_iterate w aX Xl Dl
  have cJ := abc_power_iterate w cZ Zl Dl
  have UV := abc_lift_modpow w hp xz xk zk
  have AC := abc_lift_modpow w hp XZ Xl Zl
  rcases gap with IJ|JI
  · exact apart (abc_direct_consecutive w base.1 base.2.1 base.2.2.2.2.2.1 hp pa
      IJ aI cI aJ cJ UV AC)
  exact apart (abc_direct_consecutive w base.1 base.2.1 base.2.2.2.2.2.1 hp pa
    JI aJ cJ aI cI AC UV)

#print axioms abc_direct_consecutive
#print axioms abc_direct_apart
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
