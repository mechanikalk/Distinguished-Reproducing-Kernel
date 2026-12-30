import BQCell

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c x y z : X}

/-- For magnitudes u and v the two gaps from uv to ub and then to
    ab are counts. The signs of the input rows determine the last sign. -/
theorem bq_box_mul (w : rw_marked Q e o f M D P)
    (left : Box Q e o x a) (right : Box Q e o y b)
    (xy : am_mul Q e o x y z) (ab : am_mul Q e o a b c) : Box Q e o z c := by
  obtain ⟨u,hu,⟨i,hi,ui⟩,sx⟩ := left
  obtain ⟨v,hv,⟨j,hj,vj⟩,sy⟩ := right
  have hb := count_add w hv hj vj
  obtain ⟨t,ht,uv⟩ := cd_mul w hu hv
  obtain ⟨r,_,ub⟩ := cd_mul w hu hb
  obtain ⟨l,hl,uj⟩ := cd_mul w hu hj
  obtain ⟨s,hs,ib⟩ := cd_mul w hi hb
  have tr : Within Q e o t r := ⟨l,hl,ag_distrib w vj uv uj ub⟩
  have rc : Within Q e o r c := ⟨s,hs,ad_right w (an_group w) ui ub ib ab⟩
  refine ⟨t,ht,within_trans w tr rc,?_⟩
  rcases sx with xu|ux
  · rcases sy with yv|vy
    · exact .inl (am_congr w xy uv xu yv)
    exact .inr (ag_distrib w vy uv (am_move w xy xu am_refl am_refl)
      (am_zero_right w (cd_axis w hu)))
  rcases sy with yv|vy
  · exact .inr (ad_right w (an_group w) ux uv (am_move w xy am_refl yv am_refl) am_zero_left)
  have same := signed_product_cancel w (cd_axis w hu) (cd_axis w hv) uv
    (show hs_sign Q o false u x from ux) (show hs_sign Q o false v y from vy)
  exact .inl (am_congr w xy same am_refl am_refl)

#print axioms bq_box_mul
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
