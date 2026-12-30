import OPParity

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

/-- Keep the actual coordinate x fixed in both directions. If p divides
    the norm of x+i, the same generator divides that point and p. -/
theorem op_line (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hx : rc_count Q e o x) (xx : am_mul Q e o x x a)
    (ae : IntrinsicSum Q a e b) (xi : IntrinsicSum Q x i z) :
    Gaussian Q e o i z ∧ NormAt Q e o z b ∧
      (CountPrime Q e o b ↔ PrimeEquation Q e o i z) := by
  have ie := am_one_right w (turn_axis w hi)
  have one : Whole Q e o e := .inl (count_one w)
  have hz : Gaussian Q e o i z := ⟨x,e,i,.inl hx,one,ie,xi⟩
  have zb := (norm_squares w hi (.inl hx) one ie xi xx am_one_left ae).1
  refine ⟨hz,zb,fun hp => count_prime_norm w hi hp hz zb,?_⟩
  intro prime
  have atom := (prime_iff_atom w hi).mp prime
  have hb := rc_succ (count_mul w hx hx xx) ae
  have nb := roc_live w (count_mul w hx hx xx) ae
  have ub : ¬ SameRow Q b e := fun be =>
    atom.2.2.1 ((unit_iff_norm w hi hz).mpr (row_norm_transport w zb be))
  obtain ⟨p,hp,k,hk,pk⟩ := count_prime_factor w hb nb ub
  obtain ⟨t,zt,prod⟩ := id zb
  have ht := gaussian_star w hi hz zt
  have pb : Divides Q e o i p b := ⟨k,gaussian_real w hi (.inl hk),pk⟩
  have nz := root_column w hi hp hx xi
  have nt : ¬ Divides Q e o i p t := fun pt =>
    nz (divides_star w hi pt (rc_self w hp.1) (am_star_rev w zt))
  obtain ⟨d,hd,⟨u,hu,du⟩,dz,gen⟩ :=
    row_euclidean_generator w hi (gaussian_real w hi (.inl hp.1)) hz
  have nd : ¬ SameRow Q d o := fun h => hp.2.1 ((am_zero w du).mpr (.inl h))
  have nu : ¬ LatticeUnit Q e o i u := fun unit =>
    nz (divides_trans w hi ((reverse_factor w nd hu du).mpr unit) dz)
  have non : ¬ LatticeUnit Q e o i d := by
    rintro ⟨_,v,hv,dv⟩
    exact nt (generator_cancel w hi
      (fun S lin sp sz => lin.2 hv (gen S lin sp sz) (am_reverse w dv)) ht prod pb)
  have dp := (count_prime_factor_norms w hi hp hd hu non nu du).1
  obtain ⟨v,hv,dv⟩ := dz
  have vu := (atom.2.2.2 d v hd hv dv).resolve_left non
  have pe := norm_mul w dp (unit_norm w hi vu) dv zb
  have bp := am_congr w pe (am_one_right w (ad_axis w pe)) am_refl am_refl
  exact ⟨hb,nb,ub,fun r s hr hs rs =>
    hp.2.2.2 r s hr hs (am_move w rs am_refl am_refl bp)⟩

/-- Transport the unbounded assertion with the same bound, input,
    and chosen turn. This equivalence alone gives no unbounded supply. -/
theorem op_unbounded (w : rw_marked Q e o f M D P) (hi : Turn Q e o i) :
    (∀ m, rc_count Q e o m → ∃ x a b, rc_count Q e o x ∧ Smaller Q e o m x ∧
      am_mul Q e o x x a ∧ IntrinsicSum Q a e b ∧ CountPrime Q e o b) ↔
    (∀ m, rc_count Q e o m → ∃ x z, rc_count Q e o x ∧ Smaller Q e o m x ∧
      IntrinsicSum Q x i z ∧ PrimeEquation Q e o i z) := by
  have plus := (an_group w).reversible.toProbeSum.total
  constructor
  · intro counts m hm
    obtain ⟨x,a,b,hx,lt,xx,ae,prime⟩ := counts m hm
    obtain ⟨z,xi⟩ := plus x i
    exact ⟨x,z,hx,lt,xi,(op_line w hi hx xx ae xi).2.2.mp prime⟩
  intro points m hm
  obtain ⟨x,z,hx,lt,xi,prime⟩ := points m hm
  obtain ⟨a,_,xx⟩ := cd_mul w hx hx
  obtain ⟨b,ae⟩ := plus a e
  exact ⟨x,a,b,hx,lt,xx,ae,(op_line w hi hx xx ae xi).2.2.mpr prime⟩

#print axioms op_line
#print axioms op_unbounded
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
