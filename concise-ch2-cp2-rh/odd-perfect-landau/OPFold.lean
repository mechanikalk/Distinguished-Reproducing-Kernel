import OPIncoming

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f f' a b c d g h i j k l m n p q r s t u v x y z : X}

/-- For x twice the square of t and v twice t, the square of x+1
    exceeds both x²+1 and the product of the two factors by v². -/
theorem op_fold (w : rw_marked Q e o f M D P) (ht : rc_count Q e o t)
    (tt : am_mul Q e o t t a) (aa : IntrinsicSum Q a a x) (tv : IntrinsicSum Q t t v)
    (xx : am_mul Q e o x x h) (he : IntrinsicSum Q h e b) (xe : IntrinsicSum Q x e j)
    (fv : IntrinsicSum Q f' v j) (jv : IntrinsicSum Q j v g) (hf : rc_count Q e o f') :
    am_mul Q e o f' g b := by
  have law := an_group w
  have hv := count_add w ht ht tv
  have hj := count_add w hf hv fv
  obtain ⟨u,_,tu⟩ := cd_mul w ht hv
  have tx := am_move w tu am_refl am_refl (law.single (ag_distrib w tv tt tt tu) aa)
  obtain ⟨r,_,vv⟩ := cd_mul w hv hv
  have xr := ad_right w law tv tx tx vv
  obtain ⟨m,xj,_⟩ := am_total w (ad_axis w xx) j
  obtain ⟨z,_,jj⟩ := cd_mul w hj hj
  have hm := ag_distrib w xe xx (am_one_right w (ad_axis w xx)) xj
  have mz := ad_right w law xe xj am_one_left jj
  have br := raq_medial w hm (an_swap w xe) he xr mz
  obtain ⟨p,_,fj⟩ := cd_mul w hf hj
  obtain ⟨q,_,fq⟩ := cd_mul w hf hv
  obtain ⟨s,_,vj⟩ := cd_mul w hv hj
  obtain ⟨y,fg,_⟩ := am_total w (cd_axis w hf) g
  have pq := ag_distrib w jv fj fq fg
  have qr := ag_distrib w fv (aq_comm w fq (cd_axis w hv)) vv vj
  have ps := ad_right w law fv fj vj jj
  have ry := az_rotate w (an_swap w qr) (an_swap w pq) (an_swap w ps)
  exact am_move w fg am_refl am_refl (law.cancel ry (an_swap w br) am_refl)

#print axioms op_fold
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
