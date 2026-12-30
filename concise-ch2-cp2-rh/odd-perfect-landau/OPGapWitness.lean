import OPGapLimit

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Advancing the residual r by t gives a norm t(2x+t). The same
    witness y satisfies y+1 < x+t because x+t = y+p and 1 < p. -/
theorem op_gap_witness (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (hp : rc_count Q e o p) (hr : rc_count Q e o r)
    (pr : IntrinsicSum Q p r x) (dx : IntrinsicSum Q x x u)
    (rr : am_mul Q e o r r h) (he : IntrinsicSum Q h e s)
    (pg : am_mul Q e o p g s) (ht : rc_count Q e o t)
    (tt : IntrinsicSum Q t t g) (uz : IntrinsicSum Q u t z)
    (big : Smaller Q e o e p) :
    ∃ y b c i j, rc_count Q e o y ∧ am_mul Q e o y y b ∧ IntrinsicSum Q b e c ∧
      am_mul Q e o t z c ∧ IntrinsicSum Q x t i ∧ IntrinsicSum Q y e j ∧
      Smaller Q e o j i := by
  have law := an_group w
  have plus := law.reversible.toProbeSum.total
  obtain ⟨y,rt⟩ := plus r t
  have hy := count_add w hr ht rt
  obtain ⟨m,pp⟩ := plus p p
  obtain ⟨k,ry⟩ := plus r y
  obtain ⟨i,xt⟩ := plus x t
  have py := az_rotate w pr rt xt
  have mk := raq_medial w pr py pp ry (az_rotate w dx xt uz)
  obtain ⟨a,_,pa⟩ := cd_mul w hp ht
  obtain ⟨v,_,mv⟩ := cd_mul w (count_add w hp hp pp) ht
  have vs := law.single (ad_right w law pp pa pa mv) (ag_distrib w tt pa pa pg)
  have mt := am_move w mv am_refl am_refl vs
  obtain ⟨i',_,ri⟩ := cd_mul w hr ht
  obtain ⟨j',_,yj⟩ := cd_mul w hy ht
  obtain ⟨l,_,rl⟩ := cd_mul w hr hy
  obtain ⟨n,_,kn⟩ := cd_mul w (count_add w hr hy ry) ht
  obtain ⟨b,_,yy⟩ := cd_mul w hy hy
  obtain ⟨c,be⟩ := plus b e
  have hi := ag_distrib w rt rr ri rl
  have lj := ag_distrib w rt (aq_comm w rl (cd_axis w hy)) yj yy
  have ij := ad_right w law ry ri yj kn
  have sn := bezout_translate w (az_rotate w hi ij lj) (an_swap w he) (an_swap w be)
  obtain ⟨q,_,zt⟩ := cd_mul w (count_add w (count_add w hx hx dx) ht uz) ht
  have qc := law.single (ad_right w law mk mt kn zt) sn
  have tz := aq_comm w (am_move w zt am_refl am_refl qc) (cd_axis w ht)
  obtain ⟨j,ye⟩ := plus y e
  obtain ⟨d,hd,nd,ed⟩ := big
  exact ⟨y,b,c,i,j,hy,yy,be,tz,xt,ye,d,hd,nd,bezout_translate w ed ye (an_swap w py)⟩

#print axioms op_gap_witness
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
