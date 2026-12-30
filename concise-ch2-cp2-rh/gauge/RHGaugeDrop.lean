import RHGaugeStep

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
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C E F G H I J N T U V W Y Z : X × X}
variable {R S : (X × X) → (X × X) → Prop}

/-- Transport the decomposition through a total comparison isometry.
    Linearity follows from preservation of the homogeneous form. -/
theorem gauge_push (w : rw_marked Q e o f M D P)
    (law : hs_preserves Q e o sign R) (full : hs_defined Q e R)
    (hit : R (e,x) A) (step : R (o,u) U)
    (drop : hs_drop Q e o sign o u e x q a b c z) :
    ∃ G H : X × X, R (c,z) H ∧
      hs_drop Q e o sign U.1 U.2 A.1 A.2 q G.1 G.2 H.1 H.2 := by
  obtain ⟨qe,qx,ac,bz,hx⟩ := drop
  have ra := am_closed w qe am_unit
  obtain ⟨G,h⟩ := full (a,b) ra
  obtain ⟨H,g⟩ := full (c,z) (hs_args w hx).1
  have lin := hs_preserving_rigid w law full
  have qg := lin.2.2.2 _ _ _ _ q q am_unit hit h am_refl ⟨qe,qx⟩
  have gh := lin.2.2.1 _ _ _ _ _ _ ra (hs_args w hx).1 h g step ac bz
  exact ⟨G,H,g,qg.1,qg.2,gh.1,gh.2,(law g hit o).mp hx⟩

/-- For either coordinate expand k Y + j (q Y + H) as
    (l+q)(jY) + j H, where l j = k. -/
theorem gauge_collect (w : rw_marked Q e o f M D P)
    (lj : am_mul Q e o l j k) (lq : IntrinsicSum Q l q t)
    (qy : am_mul Q e o q y a) (ab : IntrinsicSum Q a b v)
    (jy : am_mul Q e o j y c) (ky : am_mul Q e o k y d)
    (jv : am_mul Q e o j v g) (dg : IntrinsicSum Q d g u) (jb : am_mul Q e o j b h) :
    ∃ p, am_mul Q e o t c p ∧ IntrinsicSum Q p h u := by
  have lc := contact_path w lj jy ky
  obtain ⟨i,ja,_⟩ := am_total w (ad_axis w jy) a
  have qc := raq_cross w jy qy ja
  obtain ⟨p,tc,_⟩ := am_total w (an_sum_axis w (ad_axis w lj) (ad_axis w qy) lq) c
  exact ⟨p,tc,defect_assoc w (ad_right w (an_group w) lq lc qc tc)
    (ag_distrib w ab ja jb jv) dg⟩

/-- A target drop gives a second decomposition of the same image. -/
theorem gauge_pull (w : rw_marked Q e o f M D P)
    (lj : am_mul Q e o l j k) (lq : IntrinsicSum Q l q t)
    (base : hs_smul Q e o j (e,y) A) (vert : hs_smul Q e o k (e,y) B)
    (tan : hs_smul Q e o j (o,v) C)
    (bc : IntrinsicSum Q B.1 C.1 U.1) (bc' : IntrinsicSum Q B.2 C.2 U.2)
    (drop : hs_drop Q e o sign o v e y q a b c z) :
    ∃ G H : X × X, hs_smul Q e o j (c,z) H ∧
      hs_drop Q e o sign U.1 U.2 A.1 A.2 t G.1 G.2 H.1 H.2 := by
  have rj := ad_axis w base.1
  obtain ⟨i,ji,_⟩ := am_total w rj c
  obtain ⟨n,jn,_⟩ := am_total w rj z
  obtain ⟨qe,qy,ac,bz,hy⟩ := drop
  obtain ⟨p,tp,pi⟩ := gauge_collect w lj lq qe ac base.1 vert.1 tan.1 bc ji
  obtain ⟨r,tr,rn⟩ := gauge_collect w lj lq qy bz base.2 vert.2 tan.2 bc' jn
  obtain ⟨j',rj',jj',_⟩ := am_star_total w rj
  have ho := hs_first w hy ji jn (am_zero_right w rj)
  exact ⟨(p,r),(i,n),⟨ji,jn⟩,tp,tr,pi,rn,
    hs_second w ho jj' base.1 base.2 (am_zero_right w rj')⟩

#print axioms gauge_push
#print axioms gauge_collect
#print axioms gauge_pull
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
