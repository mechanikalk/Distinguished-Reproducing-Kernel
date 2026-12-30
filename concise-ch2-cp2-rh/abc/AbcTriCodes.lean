import AbcTriViews
import AbcQuietCodes

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f t z B C D' H K L R W : X}

/-- Compare the squares of the two doubled rows. The sum t is a
    count, so t² = 4K ≤ 4H² suffices even without counting its half. -/
theorem abc_tri_half_bound (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (hH : rc_count Q e o H)
    (zz : IntrinsicSum Q z z t) (sq : am_mul Q e o z z K)
    (KH : Within Q e o K H) (HH : IntrinsicSum Q H H L) : Within Q e o t L := by
  have hL := count_add w hH hH HH
  refine (abc_order w ht hL).resolve_right ?_
  rintro ⟨g,hg,ng,Lg⟩
  have nt := abc_add_live w hg hL ng (an_swap w Lg)
  obtain ⟨d,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have hd := rc_succ (count_one w) two
  obtain ⟨F,hF,dd⟩ := cd_mul w hd hd
  obtain ⟨U,hU,HH'⟩ := cd_mul w hH hH
  obtain ⟨T,_,tt⟩ := cd_mul w ht ht
  obtain ⟨V,_,LL⟩ := cd_mul w hL hL
  have dz := (ri_double w two).mpr zz
  have dH := (ri_double w two).mpr HH
  have TV := abc_mul_mono w hF hU (abc_within_self w F)
    (within_trans w KH (count_square_bound w hH HH'))
    (aq_quad w dz dz dd sq tt) (aq_quad w dH dH dd HH' LL)
  obtain ⟨A,_,tL⟩ := cd_mul w ht hL
  have VA := abc_mul_mono w hL hL ⟨g,hg,Lg⟩ (abc_within_self w L) LL tL
  exact read_no_back w ((abc_dilate w hL ht ht nt tL tt).mp ⟨g,hg,ng,Lg⟩)
    (within_trans w TV VA)

/-- An ordered pair of support codes determines the sum row, hence
    any reading of that sum which agrees on equal rows. -/
theorem abc_tri_pair_codes (w : rw_marked Q e o f M D P)
    (hB : rc_count Q e o B) (BB : am_mul Q e o B B C)
    (codes : AbcSmoothCodes Q e o B (fun x => AbcSmooth Q e o R x ∧ Within Q e o x L))
    (F : X → X → Prop)
    (agree : ∀ a b c d, F a c → F b d → SameRow Q a b → SameRow Q c d) :
    AbcSmoothCodes Q e o C (fun c => ∃ i j a,
      AbcSmooth Q e o R i ∧ AbcSmooth Q e o R j ∧ IntrinsicSum Q i j a ∧
      Within Q e o a L ∧ F a c) := by
  obtain ⟨A,cover,read⟩ := codes
  refine ⟨fun c x => ∃ i j a u v p, IntrinsicSum Q i j a ∧ F a c ∧ A i u ∧ A j v ∧
    rc_count Q e o u ∧ rc_count Q e o v ∧ Smaller Q e o v B ∧
    am_mul Q e o B u p ∧ IntrinsicSum Q p v x,?_,?_⟩
  · rintro c ⟨i,j,a,si,sj,ij,aL,ac⟩
    have iL := within_trans w (show Within Q e o i a from ⟨j,sj.1,ij⟩) aL
    have jL := within_trans w (show Within Q e o j a from ⟨i,si.1,an_swap w ij⟩) aL
    obtain ⟨u,hu,uB,iu⟩ := cover i ⟨si,iL⟩
    obtain ⟨v,hv,vB,jv⟩ := cover j ⟨sj,jL⟩
    obtain ⟨p,hp,Bu⟩ := cd_mul w hB hu
    obtain ⟨x,pv⟩ := (an_group w).reversible.toProbeSum.total p v
    exact ⟨x,count_add w hp hv pv,abc_smooth_pack w hu uB hv vB hB BB Bu pv,
      i,j,a,u,v,p,ij,ac,iu,jv,hu,hv,vB,Bu,pv⟩
  rintro c d x y ⟨i,j,a,u,v,p,ij,ac,iu,jv,hu,hv,vB,Bu,pv⟩
    ⟨l,m,b,r,s,q,lm,bd,lr,ms,hr,hs,sB,Br,qs⟩ xy
  obtain ⟨ur,vs⟩ := abc_smooth_unpack w hu hv vB hr hs sB Bu pv Br qs xy
  exact agree a b c d ac bd ((an_group w).single ((ag_rows w (read i l u r iu lr ur)
    (read j m v s jv ms vs) am_refl).mp ij) lm)

/-- Three intervals of width B² suffice for a direct support reading,
    the square of a sum, and the square of its half. -/
theorem abc_tri_codes (w : rw_marked Q e o f M D P)
    (hB : rc_count Q e o B) (nB : ¬ SameRow Q B o)
    (BB : am_mul Q e o B B C) (CC : IntrinsicSum Q C C D')
    (DC : IntrinsicSum Q D' C W) (hH : rc_count Q e o H) (HH : IntrinsicSum Q H H L)
    (codes : AbcSmoothCodes Q e o B (fun x => AbcSmooth Q e o R x ∧ Within Q e o x L)) :
    AbcSmoothCodes Q e o W (fun c => AbcTriRead Q e o R c ∧ Within Q e o c H) := by
  have hC := count_mul w hB hB BB
  have BC := divisor_within w hB (aq_live w BB nB nB) ⟨B,hB,BB⟩
  have HL : Within Q e o H L := ⟨H,hH,HH⟩
  have full := abc_tri_pair_codes w hB BB codes (fun a c => am_mul Q e o a a c)
    (fun _ _ _ _ aa bb ab => am_congr w aa bb ab ab)
  have half := abc_tri_pair_codes w hB BB codes
    (fun a c => ∃ x, IntrinsicSum Q x x a ∧ am_mul Q e o x x c) (by
      rintro a b c d ⟨x,xx,xc⟩ ⟨y,yy,yd⟩ ab
      have xy := ri_half_unique w xx yy ab
      exact am_congr w xc yd xy xy)
  obtain ⟨A,cover,read⟩ := abc_quiet_union w (count_add w hC hC CC) hC DC
    (abc_quiet_union w hC hC CC full half) (abc_quiet_widen w hC BC codes)
  refine ⟨A,?_,read⟩
  rintro c ⟨hit,cH⟩
  apply cover c
  rcases hit with sc|⟨i,j,a,si,sj,ij,aa|⟨x,xx,xc⟩⟩
  · exact .inr ⟨sc,within_trans w cH HL⟩
  · have aH := within_trans w (count_square_bound w (count_add w si.1 sj.1 ij) aa) cH
    exact .inl (.inl ⟨i,j,a,si,sj,ij,within_trans w aH HL,aa⟩)
  have aL := abc_tri_half_bound w (count_add w si.1 sj.1 ij) hH xx xc cH HH
  exact .inl (.inr ⟨i,j,a,si,sj,ij,aL,x,xx,xc⟩)

#print axioms abc_tri_half_bound
#print axioms abc_tri_pair_codes
#print axioms abc_tri_codes
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
