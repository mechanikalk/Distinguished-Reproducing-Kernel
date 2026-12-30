import Reconstruction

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

variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool}
variable {A B C E F G H I J S T U V W Y Z : X × X × X}

variable {a' b' x' y' : X}

-- Adapted from the earlier signed study, SignedMeasure.lean 55–59 and SignedScale.lean 53–105.
theorem hs_read_swap (w : rw_marked Q e o f M D P)
    (h : hs_read Q e o sign a x b y q t) : hs_read Q e o sign b y a x q t := by
  obtain ⟨i,j,c,d,r,s,xx,yy,xy,yx,ij,cd,nr,div,sum⟩ := h
  exact ⟨j,i,d,c,r,s,yy,xx,yx,xy,aq_comm w ij (hs_axis w yy),
    aq_comm w cd (hs_axis w yx),nr,div,sum⟩

theorem hs_norm (w : rw_marked Q e o f M D P)
    (h : hs_pair Q e o sign a x a x r) (lm : am_star Q e o l m)
    (la : am_mul Q e o l a a') (lx : am_mul Q e o l x x')
    (norm : am_mul Q e o l m n) (nr : am_mul Q e o n r u) :
    hs_pair Q e o sign a' x' a' x' u := by
  obtain ⟨i,mi,_⟩ := am_total w (am_star_axis w (am_star_rev w lm)) r
  obtain ⟨v,lv,_⟩ := am_total w (ad_axis w la) i
  have vu := am_congr w (am_compose w norm mi lv) nr am_refl am_refl
  exact hs_first w (hs_second w h lm la lx mi) la lx (am_move w lv am_refl am_refl vu)

/-- Numerator and denominator both acquire l times its adjoint. -/
theorem hs_scale (w : rw_marked Q e o f M D P) (nl : ¬ SameRow Q l o)
    (la : am_mul Q e o l a a') (lx : am_mul Q e o l x x')
    (h : hs_read Q e o sign a x b y q t) : hs_read Q e o sign a' x' b y q t := by
  obtain ⟨i,j,c,d,r,s,xx,yy,xy,yx,ij,cd,nr,div,sum⟩ := h
  have rl := ad_axis w lx
  have rr := am_closed w ij (hs_axis w yy)
  have tr := (hs_div_exact w rr nr).mp div
  obtain ⟨m,rm,lm,_⟩ := am_star_total w rl
  obtain ⟨n,norm,_⟩ := am_total w rl m
  have rn := am_closed w norm rm
  have nn := aq_live w norm nl (fun z => nl ((aq_star_zero w lm).mp z))
  obtain ⟨i',ni,_⟩ := am_total w rn i
  obtain ⟨c',lc,_⟩ := am_total w rl c
  obtain ⟨d',md,_⟩ := am_total w rm d
  obtain ⟨r',nr',_⟩ := am_total w rn r
  obtain ⟨s',ns,_⟩ := am_total w rn s
  obtain ⟨v,tv,_⟩ := am_total w (ad_axis w tr) r'
  have vs := az_actions w (ap_star_add w) nr' tv tr ns
  have live := aq_live w nr' nn nr
  exact ⟨i',j,c',d',r',s',hs_norm w xx lm la lx norm ni,yy,
    hs_first w xy la lx lc,hs_second w yx lm la lx md,
    am_compose w ni ij nr',aq_quad w norm cd lc md ns,live,
    (hs_div_exact w (am_closed w nr' rr) live).mpr (am_move w tv am_refl am_refl vs),sum⟩

theorem hs_scale_iff (w : rw_marked Q e o f M D P) (nl : ¬ SameRow Q l o)
    (la : am_mul Q e o l a a') (lx : am_mul Q e o l x x') :
    hs_read Q e o sign a x b y q t ↔ hs_read Q e o sign a' x' b y q t := by
  obtain ⟨j,rj,nj,_,_,jl,_⟩ := am_inverse w (ad_axis w la) nl
  have back {u v : X} (h : am_mul Q e o l u v) : am_mul Q e o j v u := by
    obtain ⟨z,jz,_⟩ := am_total w rj v
    have zu := am_congr w (am_compose w jl h jz) am_one_left am_refl am_refl
    exact am_move w jz am_refl am_refl zu
  exact ⟨hs_scale w nl la lx,hs_scale w nj (back la) (back lx)⟩

theorem hs_projective (w : rw_marked Q e o f M D P)
    (nl : ¬ SameRow Q l o) (nm : ¬ SameRow Q m o)
    (la : am_mul Q e o l a a') (lx : am_mul Q e o l x x')
    (mb : am_mul Q e o m b b') (my : am_mul Q e o m y y') :
    hs_read Q e o sign a x b y q t ↔ hs_read Q e o sign a' x' b' y' q t := by
  refine Iff.trans (hs_scale_iff w nl la lx) ?_
  exact ⟨fun h => hs_read_swap w ((hs_scale_iff w nm mb my).mp (hs_read_swap w h)),
    fun h => hs_read_swap w ((hs_scale_iff w nm mb my).mpr (hs_read_swap w h))⟩

#print axioms hs_read_swap
#print axioms hs_norm
#print axioms hs_scale
#print axioms hs_scale_iff
#print axioms hs_projective
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
