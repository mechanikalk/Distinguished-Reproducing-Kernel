import OPTriNine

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

/-- Exclude the ninefold return when the base differs from
    three. All primes of the remainder away from three
    inherit their return from the same first reading. -/
theorem op_tri_cycle {N : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hr : CountPrime Q e o r) (rd : ¬ CountDvd Q e o r d)
    (pow : rpow_at Q e o r k a) (first : DivisorRead Q e o a h b)
    (hp : CountPrime Q e o p) (bp : SameRow Q b p)
    (hx : rc_count Q e o x) (xx : IntrinsicSum Q x x n) (pe : IntrinsicSum Q p e n)
    (tx : am_mul Q e o N x m) (base : DivisorRead Q e o m j u)
    (ta : am_mul Q e o N a u) (odd : ¬ CountDvd Q e o d m) (rt : ¬ SameRow Q r t)
    (tt : am_mul Q e o t t N) : False := by
  have hd := rc_succ (count_one w) two
  have ht := count_prime_three w two three
  have dr : ¬ CountDvd Q e o d r := by
    rintro ⟨i,hi,di⟩
    have de : ¬ SameRow Q d e := fun eq => am_one_live w
      (rc_injective w two ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 eq)
    have ie := (hr.2.2.2 d i hd hi di).resolve_left de
    exact rd (cd_move w (cd_self w hr.1) am_refl
      (am_congr w di (am_one_right w (cd_axis w hd)) am_refl ie))
  obtain ⟨q,Q',i,c,H,B,y,Y,I,C,h',b',v,R,_,J,S,hq,oq,_,one,_,full,qq,scan,rh,tb,rc,
    hy,oy,_,one',_,full',yy,scan',rh',tb',rc',diff,qv,yr,_,_,⟨V,hV,tv⟩,_,_,read,sa⟩ :=
    op_tri_split w two three tt hr dr rt pow ta base odd ⟨x,hx,tx⟩
  have hQ := count_mul w hq.1 hq.1 qq
  have hY := count_mul w hy.1 hy.1 yy
  have hR := (count_read_counts w read.2).1
  obtain ⟨z,hz,qy⟩ := cd_mul w hQ hY
  have zr := am_compose w qy yr qv
  have rm : CountDvd Q e o R m := ⟨z,hz,aq_comm w zr (cd_axis w hR)⟩
  obtain ⟨l',_,zv⟩ := cd_mul w hz hV
  have nl := op_reassociate w tv (aq_comm w zv (cd_axis w hV)) (aq_comm w zr (cd_axis w hR))
  have lx := (am_cancel w (aq_live w tt ht.2.1 ht.2.1) nl tx).mpr am_refl
  obtain ⟨P,_,rr⟩ := cd_mul w hr.1 hr.1
  have once := op_cycle_once w two hr rd pow first hp bp hx pe xx rr
  have nx : ¬ SameRow Q x o := fun xo => base.1 ((am_zero w tx).mpr (.inr xo))
  obtain ⟨g,s',a',hg,rg,eg,hs,se,rs,gg⟩ :=
    op_cycle_coefficient w two hr rd pow first hp bp hx nx pe xx
  refine op_tri_nine w two three four hr rt rr hg rg eg hs se rs gg once.1 once.2 rd pow
    read sa tt hV tv (fun dz => odd (cd_trans w dz rm)) ?_ hq one full scan rh tb rc
    hy one' full' scan' rh' tb' rc' oq qq oy yy diff qy (am_move w zv am_refl am_refl lx)
  intro l hl lr diff
  have no := op_distinct_free w ht hl (fun tl => diff (am_rev tl))
  have miss : ¬ CountDvd Q e o l N := fun hit => (count_euclid w hl ht.1 ht.1 tt hit).elim no no
  have xl := (count_euclid w hl (count_mul w ht.1 ht.1 tt) hx tx (cd_trans w lr rm)).resolve_left miss
  obtain ⟨g',ke⟩ := (an_group w).reversible.toProbeSum.total k e
  obtain ⟨u',_,rg',_⟩ := rpow_total w (cd_axis w hr.1) (rc_succ (rpow_count pow) ke)
  obtain ⟨c',ru⟩ := (an_group w).reversible.toProbeSum.total r u'
  exact ⟨g',u',c',rg',ru,op_orbit_sum w two hr pow first ((ag_rows w bp am_refl am_refl).mpr pe)
    xx hl xl ke rg' ru⟩

#print axioms op_tri_cycle
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
