import RHEnergy
import RHShift
import RHScalarNorm
import RHPlaneGap

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

/-- If d* = t and n = N(d), the two cross terms in (d+t)² are n.
    The output is an identity on rows, so it needs no injectivity of names. -/
theorem residual_square (w : rw_marked Q e o f M D P)
    (dt : am_star Q e o d t) (nd : am_mul Q e o d t n)
    (dd : am_mul Q e o d d z) (tt : am_mul Q e o t t y)
    (sum : IntrinsicSum Q d t x) (xx : am_mul Q e o x x r)
    (zy : IntrinsicSum Q z y u) (nn : IntrinsicSum Q n n v) :
    IntrinsicSum Q u v r := by
  have g := an_group w
  obtain ⟨_,dx,_⟩ := am_total w (ad_axis w dd) x
  obtain ⟨_,tx,_⟩ := am_total w (ad_axis w tt) x
  exact raq_medial w (ag_distrib w sum dd nd dx)
    (ag_distrib w (an_swap w sum) tt (aq_comm w nd (am_star_axis w (am_star_rev w dt))) tx)
    zy nn (ad_right w g sum dx tx xx)

/-- Translating p by a real a adds a² and a times the trace of p. -/
theorem residual_translate (w : rw_marked Q e o f M D P)
    (real : am_star Q e o a a) (pp : am_star Q e o p q)
    (ap : IntrinsicSum Q a p b) (np : am_mul Q e o p q n)
    (aa : am_mul Q e o a a i) (pq : IntrinsicSum Q p q y)
    (ay : am_mul Q e o a y j) (sum : IntrinsicSum Q i n k) (nb : NormAt Q e o b r) :
    IntrinsicSum Q k j r := by
  have g := an_group w
  have ra := ad_axis w aa
  obtain ⟨l,aq⟩ := g.reversible.toProbeSum.total a q
  obtain ⟨_,aq',_⟩ := am_total w ra q
  obtain ⟨_,ap',_⟩ := am_total w ra p
  obtain ⟨_,al,_⟩ := am_total w ra l
  obtain ⟨_,pl,_⟩ := am_total w (ad_axis w np) l
  obtain ⟨_,br,bl⟩ := nb
  have bl' := am_move w bl am_refl (am_star_congr w br (ap_star_add w real pp ap aq) am_refl) am_refl
  exact raq_medial w (ag_distrib w aq aa aq' al)
    (ag_distrib w (an_swap w aq) np (aq_comm w ap' (ad_axis w np)) pl)
    sum (ag_distrib w (an_swap w pq) aq' ap' ay) (ad_right w g ap al pl bl')

/-- For z=d², n=N(d), p=mz, k=mn, the two terms p and k have the
    same norm, while p+p*+2k is m times the squared trace of d. -/
theorem residual_scale (w : rw_marked Q e o f M D P)
    (real : am_star Q e o m m) (dt : am_star Q e o d t)
    (nd : am_mul Q e o d t n) (dd : am_mul Q e o d d z)
    (sum : IntrinsicSum Q d t x) (xx : am_mul Q e o x x r)
    (zm : am_mul Q e o z m p) (nm : am_mul Q e o n m k)
    (kk : am_mul Q e o k k i) (rm : am_mul Q e o r m v) :
    ∃ q u j, am_star Q e o p q ∧ am_mul Q e o p q i ∧
      IntrinsicSum Q p q u ∧ IntrinsicSum Q k k j ∧ IntrinsicSum Q u j v := by
  have total := (an_group w).reversible.toProbeSum.total
  obtain ⟨y,tt,_⟩ := am_total w (am_star_axis w (am_star_rev w dt)) t
  obtain ⟨q,ym,_⟩ := am_total w (am_closed w tt (ad_axis w tt)) m
  obtain ⟨a,zy⟩ := total z y
  obtain ⟨b,nn⟩ := total n n
  obtain ⟨u,ma,_⟩ := am_total w (am_star_axis w real) a
  obtain ⟨j,mb,_⟩ := am_total w (am_star_axis w real) b
  have ab := residual_square w dt nd dd tt sum xx zy nn
  have pq := ac_star_product w (ac_star_product w dt dt dd tt) real zm ym
  obtain ⟨_,n2,_⟩ := am_total w (ad_axis w nm) n
  obtain ⟨_,m2,_⟩ := am_total w (am_star_axis w real) m
  have zy' := aq_quad w nd nd dd tt n2
  have rm' := am_star_axis w real
  have nnmm := aq_quad w nm nm n2 m2 kk
  exact ⟨q,u,j,pq,aq_quad w zy' m2 zm ym nnmm,
    ag_distrib w zy (aq_comm w zm rm') (aq_comm w ym rm') ma,
    ag_distrib w nn (aq_comm w nm rm') (aq_comm w nm rm') mb,
    ag_distrib w ab ma mb (aq_comm w rm rm')⟩

#print axioms residual_square
#print axioms residual_translate
#print axioms residual_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
