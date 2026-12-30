import AbcOccurrenceBound
import AbcOccurrenceFourth
import AbcOccurrenceCombine

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f : X}

/-- At l = 4k the estimate at l − 1 gives u^l ≤ H c t^l.
    The occurrence correction satisfies h^l ≤ C n. Multiplying
    and using cn ≤ c^4 gives g^(4k) ≤ HC (c t^k)^4, with both
    coefficients chosen before the triple. -/
theorem abc_occurrence_forward (w : rw_marked Q e o f M D P)
    (all : AbcUniform Q e o) : AbcOccurrenceBound Q e o := by
  intro k hk nk
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨i,two⟩ := plus e e
  obtain ⟨d,four⟩ := plus i i
  have prime := abc_leg_two_prime w two
  have hd := count_add w prime.1 prime.1 four
  have ii := (ri_double w two).mpr four
  have nd := aq_live w ii prime.2.1 prime.2.1
  obtain ⟨l,hl,kd⟩ := cd_mul w hk hd
  have nl := aq_live w kd nk nd
  obtain ⟨j,hj,jl⟩ := (rc_cases hl).resolve_left nl
  have nj : ¬ SameRow Q j o := by
    intro jo
    have el := (rc_add_zero w jo).mp (an_swap w jl)
    have de := (factor_one w hk hd (am_move w kd am_refl am_refl (am_rev el))).2
    exact prime.2.2.1 (factor_one w prime.1 prime.1 (am_move w ii am_refl am_refl de)).1
  obtain ⟨H,hH,nH,estimate⟩ := all j hj nj
  obtain ⟨C,hC,nC,loss⟩ := abc_occurrence_loss w hl nl
  obtain ⟨D',hD,HC⟩ := cd_mul w hH hC
  have nD := aq_live w HC nH nC
  refine ⟨D',hD,nD,?_⟩
  intro a b c t n ha hb na nb cop sum ab tc
  have hc := count_add w ha hb sum
  have nc := abc_add_live w ha hb na sum
  have ht := count_mul w ha hb ab
  have nt := aq_live w ab na nb
  have hn := count_mul w ht hc tc
  have nn := aq_live w tc nt nc
  obtain ⟨r,rad⟩ := abc_radical_exists w hn nn
  have point : AbcPoint Q e o a b c n r := ⟨ha,hb,na,nb,cop,sum,⟨t,ab,tc⟩,rad⟩
  have ne : ¬ SameRow Q n e := by
    intro en
    obtain ⟨s,hs,is'⟩ := abc_two_hits w point two
    exact prime.2.2.1 (factor_one w prime.1 hs (am_move w is' am_refl am_refl en)).1
  obtain ⟨u,g,h,data⟩ := abc_occurrence_data w hn nn ne rad
  have keep := data
  obtain ⟨_,hu,nu,ru,move,ng,_,factor,nh,uh,_⟩ := keep
  obtain ⟨x,gk,hx,nx,_⟩ := abc_power w move.1 ng hk
  obtain ⟨y,tk,hy,ny,_⟩ := abc_power w ht nt hk
  obtain ⟨z,hz,cy⟩ := cd_mul w hc hy
  obtain ⟨Z,_,Dz⟩ := cd_mul w hD hz
  refine ⟨g,x,y,z,Z,move,ng,gk,tk,cy,Dz,?_⟩
  obtain ⟨U,xd,_⟩ := abc_power w hx nx hd
  obtain ⟨V,yd,hV,_⟩ := abc_power w hy ny hd
  have gl := abc_power_iterate w gk xd kd
  have tl := abc_power_iterate w tk yd kd
  obtain ⟨X',ul,hX,_⟩ := abc_power w hu nu hl
  obtain ⟨Y,hY,_⟩ := abc_power w factor.1 nh hl
  have XY := (rpow_product w uh ul hY).mp gl
  obtain ⟨B,_,Cn⟩ := cd_mul w hC hn
  have YB := loss n r u g h Y B hn nn data hY Cn
  obtain ⟨L,cj,_⟩ := abc_power w hc nc hj
  obtain ⟨R,rl,hR,_⟩ := abc_power w rad.1 ((abc_radical_iff w hn nn).mp rad).2.1 hl
  obtain ⟨J,_,HR⟩ := cd_mul w hH hR
  have LJ := estimate a b c n r L R J point ⟨cj,⟨l,jl,rl⟩,HR⟩
  obtain ⟨I,_,Hc⟩ := cd_mul w hH hc
  obtain ⟨b',hb',cV⟩ := cd_mul w hc hV
  obtain ⟨A,_,Hb⟩ := cd_mul w hH hb'
  have XA := (abc_occurrence_lift w point ab tc hu ru jl hH Hc cj rl HR ul tl
    (am_compose w Hc cV Hb)).mp LJ
  obtain ⟨W,cd',hW,_⟩ := abc_power w hc nc hd
  obtain ⟨q,_,cn⟩ := cd_mul w hc hn
  have qW := abc_occurrence_growth_gap w point two four cd' cn
  obtain ⟨S,hS,WV⟩ := cd_mul w hW hV
  obtain ⟨T,_,DS⟩ := cd_mul w hD hS
  have UT := abc_occurrence_combine w hc hn hV hX hH hC hW cV Hb Cn XA YB cn qW HC XY WV DS
  exact abc_occurrence_fourth w hx nx hz (aq_live w cy nc ny) hD nD hd nd xd
    ((rpow_product w cy cd' yd).mpr WV) DS Dz UT

#print axioms abc_occurrence_forward
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
