import OPLowerFar

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Doubling h gives an even input x whose norm has least prime
    divisor p. The square of p still divides the norm at (p+2)h.
    Both readings use the same h beyond the prescribed bound. -/
theorem op_loose_count (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hp : CountPrime Q e o p) (odd : ¬ CountDvd Q e o d p)
    (root : TurnRoot Q e o p) (pp : am_mul Q e o p p q)
    (pd : IntrinsicSum Q p d g) (hm : rc_count Q e o m) :
    ∃ h z c s x a b, rc_count Q e o h ∧ Smaller Q e o m h ∧ am_mul Q e o g h z ∧
      am_mul Q e o z z c ∧ IntrinsicSum Q c e s ∧ CountDvd Q e o q s ∧
      IntrinsicSum Q h h x ∧ am_mul Q e o x x a ∧ IntrinsicSum Q a e b ∧
      Smaller Q e o p x ∧ CountDvd Q e o p b ∧ (¬ CountPrime Q e o b) ∧
      ∀ r, CountPrime Q e o r → Smaller Q e o r p → ¬ CountDvd Q e o r b := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨i,mp⟩ := plus m p
  obtain ⟨h,z,c,s,hh,ih,gh,zz,ce,qs,all⟩ :=
    op_loose_root w two hp odd root pp pd (count_add w hm hp.1 mp)
  have mh := (op_bound w hh hm).resolve_left (fun hle =>
    read_no_back w ih (within_trans w hle ⟨p,hp.1,mp⟩))
  obtain ⟨x,dbl⟩ := plus h h
  have hx := count_add w hh hh dbl
  have px := (op_bound w hx hp.1).resolve_left (fun xp =>
    read_no_back w ih (within_trans w ⟨h,hh,dbl⟩ (within_trans w xp ⟨m,hm,an_swap w mp⟩)))
  obtain ⟨a,ha,xx⟩ := cd_mul w hx hx
  obtain ⟨b,ae⟩ := plus a e
  obtain ⟨j,v,pa,bj,matchQ⟩ := op_lift_gap w two hp.1 pd pp hh dbl gh xx ae zz ce
  have pv := cd_trans w (show CountDvd Q e o p q from ⟨p,hp.1,pp⟩) (matchQ.mp qs)
  have pb := cd_diff w hp.1 (rc_succ ha ae) ⟨a,ha,pa⟩ pv (an_swap w bj)
  obtain ⟨l,hl,_,pl⟩ := id px
  have nx : ¬ SameRow Q x o := fun xo => hp.2.1
    (ro_proper w (roc_nonnegative w hp.1) (roc_nonnegative w hl)
      ((ag_rows w am_refl am_refl xo).mp pl)).1
  refine ⟨h,z,c,s,x,a,b,hh,mh,gh,zz,ce,qs,dbl,xx,ae,px,pb,
    fun prime => (op_sieve w hx nx xx ae).mp prime p hp ⟨l,hl,pl⟩ pb,?_⟩
  intro r hr rp rb
  have rh := all r hr rp
  have ra : CountDvd Q e o r a := cd_trans w (cd_add w rh rh dbl) ⟨x,hx,xx⟩
  obtain ⟨k,hk,rk⟩ := cd_diff w hr.1 (count_one w) ra rb ae
  exact hr.2.2.1 (factor_one w hr.1 hk rk).1

#print axioms op_loose_count
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
