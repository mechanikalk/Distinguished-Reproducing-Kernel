import SignedCycles

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {A B C E F G T U V W Z : X × X}
variable {R : (X × X) → (X × X) → Prop}
variable {H J N H' J' N' : X → Prop}

/-- Joint rescaling of a homogeneous scalar coordinate and its plane row. -/
def hs_smul (Q : X → X → Prop) (e o l : X) (A U : X × X) :=
  am_mul Q e o l A.1 U.1 ∧ am_mul Q e o l A.2 U.2

/-- Every old value has a new representative with multiplier l. -/
def hs_lift (Q : X → X → Prop) (e o l : X) (H J : X → Prop) :=
  ∀ i, H i → Aligned Q e i ∧ ∃ j, J j ∧ am_mul Q e o l i j

theorem hs_lift_first (w : rw_marked Q e o f M D P) (sign : Bool) (B : X × X)
    (h : hs_smul Q e o l A U) :
    hs_lift Q e o l (hs_form Q e o sign A B) (hs_form Q e o sign U B) := by
  intro i hi
  obtain ⟨j,li,_⟩ := am_total w (ad_axis w h.1) i
  exact ⟨hs_axis w hi,j,hs_first w hi h.1 h.2 li,li⟩

theorem hs_lift_second (w : rw_marked Q e o f M D P) (sign : Bool) (A : X × X)
    (h : hs_smul Q e o l B V) (lm : am_star Q e o l m) :
    hs_lift Q e o m (hs_form Q e o sign A B) (hs_form Q e o sign A V) := by
  intro i hi
  obtain ⟨j,mi,_⟩ := am_total w (am_star_axis w (am_star_rev w lm)) i
  exact ⟨hs_axis w hi,j,hs_second w hi lm h.1 h.2 mi,mi⟩

theorem hs_lift_times (w : rw_marked Q e o f M D P) (lm : am_mul Q e o l m n)
    (h : hs_lift Q e o l H H') (g : hs_lift Q e o m J J') :
    hs_lift Q e o n (hs_times Q e o H J) (hs_times Q e o H' J') := by
  rintro r ⟨i,j,hi,hj,ij⟩
  obtain ⟨_,p,hp,li⟩ := h i hi
  obtain ⟨rj,q,hq,mj⟩ := g j hj
  obtain ⟨s,nr,_⟩ := am_total w (am_closed w lm (ad_axis w mj)) r
  exact ⟨am_closed w ij rj,s,⟨p,q,hp,hq,aq_quad w lm ij li mj nr⟩,nr⟩

theorem hs_lift_twice (w : rw_marked Q e o f M D P) (ml : am_mul Q e o m l n)
    (h : hs_lift Q e o l H J) (g : hs_lift Q e o m J N) : hs_lift Q e o n H N := by
  intro i hi
  obtain ⟨ri,j,hj,li⟩ := h i hi
  obtain ⟨_,k,hk,mj⟩ := g j hj
  exact ⟨ri,k,hk,am_compose w ml li mj⟩

theorem hs_lift_ratio (w : rw_marked Q e o f M D P) (nl : ¬ SameRow Q l o)
    (h : hs_lift Q e o l H H') (g : hs_lift Q e o l J J')
    (hr : hs_ratio Q e o H J r) : hs_ratio Q e o H' J' r := by
  obtain ⟨i,j,hi,hj,nj,div⟩ := hr
  obtain ⟨_,p,hp,li⟩ := h i hi
  obtain ⟨rj,q,hq,lj⟩ := g j hj
  have nq := aq_live w lj nl nj
  have rq := aq_quad w am_one_left ((hs_div_exact w rj nj).mp div) am_one_left lj li
  exact ⟨p,q,hp,hq,nq,(hs_div_exact w (am_closed w lj rj) nq).mpr rq⟩

/-- The two products pick up exactly the same multiplier. No assumption
    on the numerator is needed. -/
theorem hs_cross_scale (w : rw_marked Q e o f M D P)
    (na : ¬ SameRow Q a o) (nb : ¬ SameRow Q b o)
    (nc : ¬ SameRow Q c o) (nd : ¬ SameRow Q d o)
    (au : hs_smul Q e o a A U) (bv : hs_smul Q e o b B V)
    (cw : hs_smul Q e o c C W) (ez : hs_smul Q e o d E Z)
    (h : hs_cross Q e o sign A B C E r) : hs_cross Q e o sign U V W Z r := by
  obtain ⟨i,ab,_⟩ := am_total w (ad_axis w au.1) b
  obtain ⟨x,rx,cx,_⟩ := am_star_total w (ad_axis w cw.1)
  obtain ⟨y,ry,dy,_⟩ := am_star_total w (ad_axis w ez.1)
  obtain ⟨j,xy,_⟩ := am_total w rx y
  obtain ⟨n,ji,_⟩ := am_total w (am_closed w xy ry) i
  have nj := aq_live w xy (fun z' => nc ((aq_star_zero w cx).mp z'))
    (fun z' => nd ((aq_star_zero w dy).mp z'))
  have nn := aq_live w ji nj (aq_live w ab na nb)
  exact hs_lift_ratio w nn
    (hs_lift_twice w ji
      (hs_lift_times w ab (hs_lift_first w sign C au) (hs_lift_first w sign E bv))
      (hs_lift_times w xy (hs_lift_second w sign U cw cx) (hs_lift_second w sign V ez dy)))
    (hs_lift_twice w ji
      (hs_lift_times w ab (hs_lift_first w sign E au) (hs_lift_first w sign C bv))
      (hs_lift_times w (aq_comm w xy ry) (hs_lift_second w sign U ez dy) (hs_lift_second w sign V cw cx))) h

theorem hs_omega_scale (w : rw_marked Q e o f M D P)
    (na : ¬ SameRow Q a o) (nb : ¬ SameRow Q b o) (nc : ¬ SameRow Q c o)
    (au : hs_smul Q e o a A U) (bv : hs_smul Q e o b B V) (cw : hs_smul Q e o c C W)
    (h : hs_omega Q e o sign A B C r) : hs_omega Q e o sign U V W r := by
  obtain ⟨i,ab,_⟩ := am_total w (ad_axis w au.1) b
  obtain ⟨j,ic,_⟩ := am_total w (am_closed w ab (ad_axis w bv.1)) c
  obtain ⟨x,rx,ax,_⟩ := am_star_total w (ad_axis w au.1)
  obtain ⟨y,ry,by',_⟩ := am_star_total w (ad_axis w bv.1)
  obtain ⟨z,rz,cz,_⟩ := am_star_total w (ad_axis w cw.1)
  obtain ⟨p,xy,_⟩ := am_total w rx y
  obtain ⟨q,yz,_⟩ := am_total w ry z
  obtain ⟨k,pz,_⟩ := am_total w (am_closed w xy ry) z
  have qx := am_compose w (aq_comm w yz rz) (aq_comm w xy ry) (aq_comm w pz rz)
  obtain ⟨n,kj,_⟩ := am_total w (am_closed w pz rz) j
  have nk := aq_live w pz (aq_live w xy (fun h' => na ((aq_star_zero w ax).mp h'))
    (fun h' => nb ((aq_star_zero w by').mp h'))) (fun h' => nc ((aq_star_zero w cz).mp h'))
  have nn := aq_live w kj nk (aq_live w ic (aq_live w ab na nb) nc)
  exact hs_lift_ratio w nn
    (hs_lift_twice w kj
      (hs_lift_times w ic (hs_lift_times w ab (hs_lift_first w sign B au)
        (hs_lift_first w sign C bv)) (hs_lift_first w sign A cw))
      (hs_lift_times w qx (hs_lift_times w yz (hs_lift_second w sign U bv by')
        (hs_lift_second w sign V cw cz)) (hs_lift_second w sign W au ax)))
    (hs_lift_twice w kj
      (hs_lift_times w ic (hs_lift_times w ab (hs_lift_first w sign A au)
        (hs_lift_first w sign B bv)) (hs_lift_first w sign C cw))
      (hs_lift_times w pz (hs_lift_times w xy (hs_lift_second w sign U au ax)
        (hs_lift_second w sign V bv by')) (hs_lift_second w sign W cw cz))) h

/-- Scalar cancellation before specializing the four entries to a form.
    The last two column factors may in particular be adjoints. -/
theorem hs_entries (w : rw_marked Q e o f M D P)
    {i' j' k' l' : X}
    (na : ¬ SameRow Q a o) (nb : ¬ SameRow Q b o)
    (nc : ¬ SameRow Q c o) (nd : ¬ SameRow Q d o)
    (ac : am_mul Q e o a c x) (bd : am_mul Q e o b d y)
    (ad : am_mul Q e o a d u) (bc : am_mul Q e o b c v)
    (rc : Aligned Q e c) (rd : Aligned Q e d)
    (xi : am_mul Q e o x i i') (yj : am_mul Q e o y j j')
    (uk : am_mul Q e o u k k') (vl : am_mul Q e o v l l')
    (ij : am_mul Q e o i j p) (kl : am_mul Q e o k l q) (rq : Aligned Q e q)
    (nq : ¬ SameRow Q q o) (div : hs_div Q e o p q r) :
    ∃ p' q', am_mul Q e o i' j' p' ∧ am_mul Q e o k' l' q' ∧
      ¬ SameRow Q q' o ∧ hs_div Q e o p' q' r := by
  obtain ⟨s,ab,_⟩ := am_total w (ad_axis w ac) b
  obtain ⟨t,cd,_⟩ := am_total w rc d
  obtain ⟨m,st,_⟩ := am_total w (am_closed w ab (ad_axis w bd)) t
  have rm := am_closed w st (am_closed w cd rd)
  obtain ⟨p',mp,_⟩ := am_total w rm p
  obtain ⟨q',mq,_⟩ := am_total w rm q
  have xy := aq_quad w ab cd ac bd st
  have uv := aq_quad w ab (aq_comm w cd rd) ad bc st
  have live := aq_live w mq (aq_live w st (aq_live w ab na nb) (aq_live w cd nc nd)) nq
  have qr := aq_quad w am_one_left ((hs_div_exact w rq nq).mp div) am_one_left mq mp
  exact ⟨p',q',aq_quad w xy ij xi yj mp,aq_quad w uv kl uk vl mq,
    live,(hs_div_exact w (am_closed w mq rq) live).mpr qr⟩

#print axioms hs_smul
#print axioms hs_lift
#print axioms hs_lift_first
#print axioms hs_lift_second
#print axioms hs_lift_times
#print axioms hs_lift_twice
#print axioms hs_lift_ratio
#print axioms hs_cross_scale
#print axioms hs_omega_scale
#print axioms hs_entries
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
