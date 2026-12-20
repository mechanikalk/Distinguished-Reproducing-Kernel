import AbcTail
import AbcHeight
import AbcWitness
import AbcSupport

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

/-- A square dominating the product forces its root to dominate
    the height. In particular this holds for the cube-free case. -/
theorem abc_cubefree (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r) (two : IntrinsicSum Q e e d)
    (cap : AbcCap Q e o n d) : Within Q e o c r := by
  obtain ⟨_,_,hn,nn,hr,nr,_⟩ := abc_positive w point
  obtain ⟨ha,hb,na,nb,_,sum,⟨t,ab,tc⟩,rad⟩ := point
  obtain ⟨z,_,rr⟩ := cd_mul w hr hr
  have div := (abc_square_iff w hn nn rad two rr).mp cap
  exact abc_height w ha hb hr na nb sum ab tc rr (divisor_within w hn (aq_live w rr nr nr) div)

/-- Every exception has a prime occurring at least three times.
    Produce the actual prime and a power dividing the product. -/
theorem abc_exception (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (rc : Smaller Q e o r c) :
    ∃ p j m, CountPrime Q e o p ∧ CountMultiplicity Q e o p n j ∧
      Within Q e o t j ∧ rpow_at Q e o p t m ∧ CountDvd Q e o m n := by
  obtain ⟨_,_,hn,nn,_⟩ := abc_positive w point
  have hd := rc_succ (count_one w) two
  obtain ⟨p,j,hp,tj,g,hg,ng,dg⟩ := abc_over_cap w hn nn hd
    (fun cap => read_no_back w rc (abc_cubefree w point two cap))
  obtain ⟨u,hu,ug⟩ := (rc_cases hg).resolve_left ng
  obtain ⟨v,tu⟩ := (an_group w).reversible.toProbeSum.total t u
  have vj := (an_group w).single (az_rotate w three (an_swap w ug) tu) dg
  have tj' : Within Q e o t j := ⟨u,hu,(ag_rows w am_refl am_refl vj).mp tu⟩
  obtain ⟨m,pm,_⟩ := abc_power w hp.1 hp.2.1 (rc_succ hd three)
  exact ⟨p,j,m,hp,tj,tj',pm,(multiplicity_power_test w hp tj pm).mpr tj'⟩

theorem abc_small_example (w : rw_marked Q e o f M D P) :
    ∃ d, IntrinsicSum Q e e d ∧ AbcPoint Q e o e e d d d ∧ AbcCap Q e o d d := by
  obtain ⟨d,_,_,two,_,_,hd,_⟩ := abc_support_example w
  have cop : CountCoprime Q e o e e := by
    rintro p hp ⟨y,hy,py⟩ _
    exact (factor_one w hp hy py).1
  have rad : AbcRadical Q e o d d :=
    ⟨hd.1,fun _ _ => ⟨fun dv _ _ _ _ pd => cd_trans w pd dv,
      fun all => all d hd.1 hd.2.1 ((count_image_prime w hd.1 hd.2.1).mp hd) (cd_self w hd.1)⟩⟩
  obtain ⟨m,_,dd⟩ := cd_mul w hd.1 hd.1
  exact ⟨d,two,⟨count_one w,count_one w,am_one_live w,am_one_live w,cop,two,
    ⟨e,am_one_left,am_one_left⟩,rad⟩,(abc_square_iff w hd.1 hd.2.1 rad two dd).mpr ⟨d,hd.1,dd⟩⟩

theorem abc_power_exception (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r) (kl : IntrinsicSum Q k e l)
    (ck : rpow_at Q e o c k x) (rl : rpow_at Q e o r l y)
    (yx : Smaller Q e o y x) : Smaller Q e o r c := by
  obtain ⟨hc,nc,_,_,hr,_⟩ := abc_positive w point
  exact (abc_order w hc hr).resolve_left
    (fun cr => read_no_back w yx (abc_power_step w hc hr nc cr (rpow_count ck) kl ck rl))

#print axioms abc_cubefree
#print axioms abc_exception
#print axioms abc_small_example
#print axioms abc_power_exception
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
