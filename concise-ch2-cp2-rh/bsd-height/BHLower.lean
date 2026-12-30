import BHOrder
import BHCancel

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}


variable {g h A B C D' E F G H J N R S T U V W Y Z : X}

/-- A live count different from the unit includes two units. -/
theorem bh_two (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e n)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o) (ne : ¬ SameRow Q x e) :
    Within Q e o n x := by
  obtain ⟨a,ha,ax⟩ := (rc_cases hx).resolve_left nx
  have na := fun ao => ne (am_rev ((rc_add_zero w ao).mp (an_swap w ax)))
  obtain ⟨b,hb,ba⟩ := (rc_cases ha).resolve_left na
  exact ⟨b,hb,an_swap w (az_rotate w ba two ax)⟩

/-- Both factors of the reduced product are units exactly in
    the exceptional case needed here, the row of (2,4). -/
theorem bh_base (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e n)
    (form : BHForm Q e o q a b A B C)
    (xr : IntrinsicSum Q x n r) (Br : am_mul Q e o B r A)
    (an : SameRow Q a n) (be : SameRow Q b e) : SameRow Q n x := by
  obtain ⟨_,_,_,_,_,_,aa,bb,_⟩ := form
  have Be := am_congr w bb am_one_left be be
  have nn := am_move w aa an an am_refl
  have Ar := am_congr w Br am_one_left Be am_refl
  exact (an_group w).cancel ((ri_double w two).mp nn) (an_swap w xr) Ar

/-- Given the factor of four in the even case, cancel two
    copies of the doubled unit. The remaining factor is (a/2)b. -/
theorem bh_even_bound (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (nn : am_mul Q e o n n j)
    (form : BHForm Q e o q a b A B C)
    (xr : IntrinsicSum Q x n r) (Br : am_mul Q e o B r A)
    (ab : am_mul Q e o a b l) (lc : am_mul Q e o l C m) (nt : am_mul Q e o n m t)
    (nd : ¬ SameRow Q d o) (na : CountDvd Q e o n a)
    (jd : am_mul Q e o j d v) (tv : CountDvd Q e o t v)
    (nC : am_mul Q e o n C s) :
    SameRow Q n x ∨ Within Q e o s d := by
  obtain ⟨u,hu,nu⟩ := na
  obtain ⟨ha,hb,hC,live,nb,_⟩ := id form
  have hn := rc_succ (count_one w) two
  obtain ⟨p,hp,ub⟩ := cd_mul w hu hb
  rcases hs_row_cases w p e with pe|ne
  · obtain ⟨ue,be⟩ := factor_one w hu hb (am_move w ub am_refl am_refl pe)
    exact .inl (bh_base w two form xr Br (am_congr w nu
      (am_one_right w (cd_axis w hn)) am_refl ue) be)
  have np := aq_live w ub (fun uo => live ((am_zero w nu).mpr (.inr uo))) nb
  obtain ⟨z,hz,nz⟩ := bh_two w two hp np ne
  obtain ⟨g,hg,pC⟩ := cd_mul w hp hC
  obtain ⟨b',hb',zC⟩ := cd_mul w hz hC
  refine .inr (within_trans w ⟨b',hb',ad_right w (an_group w) nz nC zC pC⟩
    (bh_divisor w hg nd ?_))
  have rn := cd_axis w hn
  obtain ⟨_,np',_⟩ := am_total w rn p
  have nl := am_move w np' am_refl am_refl (am_rev (am_assoc w nu ub ab np'))
  obtain ⟨_,ng,_⟩ := am_total w rn g
  have nm := am_move w ng am_refl am_refl (am_rev (am_assoc w nl pC lc ng))
  have jg := am_compose w nn nm nt
  obtain ⟨u',hu',tu⟩ := tv
  obtain ⟨d',_,gu⟩ := cd_mul w hg hu'
  obtain ⟨_,jd',_⟩ := am_total w (ad_axis w jd) d'
  have nj := aq_live w nn (ri_two_live w two) (ri_two_live w two)
  exact ⟨u',hu',am_move w gu am_refl am_refl
    ((am_cancel w nj jd' jd).mpr (am_rev (am_assoc w jg gu tu jd')))⟩

theorem bh_lower (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j) (qj : am_mul Q e o q j k)
    (form : BHForm Q e o q a b A B C)
    (xr : IntrinsicSum Q x n r) (Br : am_mul Q e o B r A)
    (num : BHNum Q e o k A B N)
    (ab : am_mul Q e o a b l) (lc : am_mul Q e o l C m) (nt : am_mul Q e o n m t)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (dN : am_mul Q e o d N Y) (div : CountDvd Q e o t Y)
    (nC : am_mul Q e o n C s) : SameRow Q n x ∨ Within Q e o s d := by
  rcases bh_cancel w two en nn qj form num ab lc nt hd dN div with td|⟨na,v,jd,tv⟩
  · have hl := count_mul w form.1 form.2.1 ab
    have hC := form.2.2.1
    have prod := am_compose w nC (aq_comm w lc (cd_axis w hC)) nt
    exact .inr (bh_divisor w (count_mul w (rc_succ (count_one w) two) hC nC) nd
      (cd_trans w ⟨l,hl,prod⟩ td))
  exact bh_even_bound w two nn form xr Br ab lc nt nd na jd tv nC

#print axioms bh_two
#print axioms bh_base
#print axioms bh_even_bound
#print axioms bh_lower
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
