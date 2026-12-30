import AbcOddChain
import AbcLargeTerm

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

/-- Relate the two radicals on the same observation. The odd
    component contributes its full radical. Every other prime image
    is already met by two or three. -/
theorem abc_odd_point (w : rw_marked Q e o f M D P) {E N : X}
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (dd : am_mul Q e o d d h) (dh : am_mul Q e o d h E)
    (tt : am_mul Q e o t t N) (dt : am_mul Q e o d t m)
    (part : AbcOddPart Q e o d E N i u b c v) (vs : AbcRadical Q e o v s) :
    ∃ n r, AbcPoint Q e o e b c n r ∧ CountDvd Q e o s r ∧
      ∀ y, am_mul Q e o m s y → CountDvd Q e o r y := by
  obtain ⟨du,nc,hv,nv,_,eb,g,eu,gv⟩ := part
  have hd := rc_succ (count_one w) two
  have nd := roc_live w (count_one w) two
  have ht := rc_succ hd three
  have hh := count_mul w hd hd dd
  have hE := count_mul w hd hh dh
  have hu := abc_power_count w hd du
  have hg := count_mul w hE hu eu
  have ng := aq_live w eu (aq_live w dh nd (aq_live w dd nd nd)) (abc_power_live w hd nd du)
  have hb := count_mul w hg hv gv
  have nb := aq_live w gv ng nv
  have hc := count_add w (count_one w) hb eb
  have cc := abc_add_live w (count_one w) hb (am_one_live w) eb
  have cop : CountCoprime Q e o e b := by
    rintro p hp ⟨z,hz,pz⟩ _
    exact (factor_one w hp hz pz).1
  obtain ⟨n,hn,bc⟩ := cd_mul w hb hc
  obtain ⟨r,rad⟩ := abc_radical_exists w hn (aq_live w bc nb cc)
  have vn := cd_trans w (show CountDvd Q e o v b from ⟨g,hg,aq_comm w gv (cd_axis w hv)⟩)
    (show CountDvd Q e o b n from ⟨c,hc,bc⟩)
  refine ⟨n,r,⟨count_one w,hb,am_one_live w,nb,cop,eb,⟨b,am_one_left,bc⟩,rad⟩,
    abc_divisor_radical w vn vs rad,?_⟩
  intro y ms
  have hm := count_mul w hd ht dt
  refine (rad.2 y (count_mul w hm vs.1 ms)).mpr ?_
  intro p hp np cover pn
  have prime := (count_image_prime w hp np).mpr cover
  have my : CountDvd Q e o m y := ⟨s,vs.1,ms⟩
  rcases count_euclid w prime hb hc bc pn with pb|pc
  · rcases count_euclid w prime hg hv gv pb with pg|pv
    · have pd : CountDvd Q e o p d := by
        rcases count_euclid w prime hE hu eu pg with pE|pu
        · rcases count_euclid w prime hd hh dh pE with pd|ph
          · exact pd
          exact (count_euclid w prime hd hd dd ph).elim (fun v => v) (fun v => v)
        exact abc_prime_of_power w prime hd du pu
      exact cd_trans w (cd_trans w pd ⟨t,ht,dt⟩) my
    have ps := (vs.2 s vs.1).mp (cd_self w vs.1) p hp np cover pv
    exact cd_trans w ps ⟨m,hm,aq_comm w ms (cd_axis w vs.1)⟩
  have pN := abc_prime_of_power w prime (count_mul w ht ht tt) nc pc
  have pt := (count_euclid w prime ht ht tt pN).elim (fun v => v) (fun v => v)
  exact cd_trans w (cd_trans w pt ⟨d,hd,aq_comm w dt (cd_axis w ht)⟩) my

/-- Bound the height by sixteen times u*v. -/
theorem abc_odd_ceiling (w : rw_marked Q e o f M D P) {E N F : X}
    (two : IntrinsicSum Q e e d) (hE : rc_count Q e o E)
    (dE : am_mul Q e o d E F) (part : AbcOddPart Q e o d E N i u b c v)
    (point : AbcPoint Q e o e b c n r)
    (uv : am_mul Q e o u v g) (Fg : am_mul Q e o F g y) :
    Within Q e o c y := by
  obtain ⟨du,_,hv,_,_,eb,z,eu,zv⟩ := part
  obtain ⟨x,_,Ex⟩ := cd_mul w hE (count_mul w (abc_power_count w (rc_succ (count_one w) two)
    du) hv uv)
  have Eg := am_move w Ex am_refl am_refl (am_rev (am_assoc w eu uv zv Ex))
  obtain ⟨t,_,dt⟩ := cd_mul w (rc_succ (count_one w) two) point.2.1
  exact abc_double_ceiling w two point.2.1 point.2.2.2.1 eb
    (am_move w dt am_refl am_refl (am_rev (am_assoc w dE Eg Fg dt)))

#print axioms abc_odd_point
#print axioms abc_odd_ceiling
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
