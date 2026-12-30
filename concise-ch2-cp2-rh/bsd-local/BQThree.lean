import BQCell
import BHCBase
import BPGap

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f c j n p q : X}

/-- Reduce the two given points and complete the second ordinate to p.
    The complementary ordinates have congruent squares because their
    sum is p. A coincidence would make two divide the prime. -/
theorem bq_three (w : rw_marked Q e o f M D P)
    (prime : CountPrime Q e o n) (two : IntrinsicSum Q e e n)
    (en : IntrinsicSum Q e n q) (nn : am_mul Q e o n n j)
    (E : FibrePoint Q e o c e q) (G : FibrePoint Q e o c n j)
    (hp : CountPrime Q e o p) (pn : ¬ SameRow Q p n) :
    ∃ u v r, Smaller Q e o e p ∧ Smaller Q e o n p ∧
      rc_count Q e o u ∧ Smaller Q e o u p ∧ rc_count Q e o v ∧ Smaller Q e o v p ∧
      rc_count Q e o r ∧ Smaller Q e o r p ∧ ¬ SameRow Q v r ∧
      BQPoint Q e o p c e u ∧ BQPoint Q e o p c n v ∧ BQPoint Q e o p c n r := by
  obtain ⟨a,ha,ae⟩ := (rc_cases hp.1).resolve_left hp.2.1
  have na : ¬ SameRow Q a o := fun ao =>
    hp.2.2.1 (am_rev ((rc_add_zero w ao).mp (an_swap w ae)))
  obtain ⟨b,hb,be⟩ := (rc_cases ha).resolve_left na
  have bn := az_rotate w be two ae
  have nb : ¬ SameRow Q b o := fun bo => pn (am_rev ((rc_add_zero w bo).mp (an_swap w bn)))
  have hq := count_add w (count_one w) prime.1 en
  have hj := count_mul w prime.1 prime.1 nn
  obtain ⟨i,u,hi,hu,up,_,pi',su⟩ := residue_exists w hq hp.1 hp.2.1
  obtain ⟨k,v,hk,hv,⟨r,hr,nr,vr⟩,_,pk,sv⟩ := residue_exists w hj hp.1 hp.2.1
  have nv : ¬ SameRow Q v o := by
    intro vo
    have pj : CountDvd Q e o p j :=
      ⟨k,hk,am_move w pk am_refl am_refl ((rc_add_zero w vo).mp sv)⟩
    exact pn (bhc_prime w hp prime ((bhc_square w hp prime.1 nn).mp pj))
  have diff : ¬ SameRow Q v r := by
    intro eq
    have vp := (ag_rows w am_refl (am_rev eq) am_refl).mp vr
    exact pn (am_rev (bhc_prime w prime hp ⟨v,hv,(ri_double w two).mpr vp⟩))
  have lower {x y z : X} (pt : FibrePoint Q e o c x y)
      (yz : CongruentCount Q e o p y z) : BQPoint Q e o p c x z := by
    obtain ⟨l,m,xl,yy,lc⟩ := pt
    have hz := (residue_counts w hp.1 yz).2
    obtain ⟨d,_,zz⟩ := cd_mul w hz hz
    exact ⟨l,m,d,xl,lc,zz,residue_mul w hp.1 hp.2.1 yz yz yy zz⟩
  have eu := lower E (residue_symm (residue_add_multiple w hu hp.1 hp.2.1 hi pi' (an_swap w su)))
  have point := lower G (residue_symm (residue_add_multiple w hv hp.1 hp.2.1 hk pk (an_swap w sv)))
  refine ⟨u,v,r,⟨a,ha,na,an_swap w ae⟩,⟨b,hb,nb,an_swap w bn⟩,
    hu,up,hv,⟨r,hr,nr,vr⟩,hr,⟨v,hv,nv,an_swap w vr⟩,diff,eu,point,?_⟩
  obtain ⟨l,m,h,xl,lc,vv,con⟩ := point
  obtain ⟨d,hd,rr⟩ := cd_mul w hr hr
  refine ⟨l,m,d,xl,lc,rr,residue_trans w hp.1 con ?_⟩
  obtain ⟨t,ht,gap⟩ := rc_distance w hv hr
  obtain ⟨z,_,tp⟩ := cd_mul w ht hp.1
  have pz := aq_comm w tp (cd_axis w hp.1)
  rcases gap with vt|rt
  · exact residue_add_multiple w (count_mul w hv hv vv) hp.1 hp.2.1 ht pz
      (bp_square_gap w vv rr vr vt tp)
  exact residue_symm (residue_add_multiple w hd hp.1 hp.2.1 ht pz
    (bp_square_gap w rr vv (an_swap w vr) rt tp))

#print axioms bq_three
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
