import RHPrimeOrder

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f u h v g d l z n x j y k a : X}

/-- The oriented area d of the columns (u,h) and (v,g) satisfies vh + d = ug. -/
def Area (Q : X → X → Prop) (e o u h v g d : X) : Prop :=
  ∃ a b, am_mul Q e o u g a ∧ am_mul Q e o v h b ∧ IntrinsicSum Q b d a

theorem area_unique (w : rw_marked Q e o f M D P)
    (a : Area Q e o u h v g d) (b : Area Q e o u h v g l) : SameRow Q d l := by
  obtain ⟨_,_,ug,vh,first⟩ := a
  obtain ⟨_,_,ug',vh',second⟩ := b
  have eq := am_congr w vh vh' am_refl am_refl
  exact (an_group w).cancel ((ag_rows w eq am_refl am_refl).mp first) second
    (am_congr w ug ug' am_refl am_refl)

/-- A common step multiplies oriented area by n. The two shears add
    equal cross terms to both products, first z u v and then j k. -/
theorem area_step (w : rw_marked Q e o f M D P)
    (ru : Aligned Q e u) (rh : Aligned Q e h) (rv : Aligned Q e v) (rg : Aligned Q e g)
    (one : NormStep Q e o z n u h x j) (two : NormStep Q e o z n v g y k)
    (prev : Area Q e o u h v g d) (nd : am_mul Q e o n d a) :
    Area Q e o x j y k a := by
  obtain ⟨_,_,zu,hj,nu,nj⟩ := one
  obtain ⟨_,_,zv,gk,nv,nk⟩ := two
  obtain ⟨_,_,ug,vh,old⟩ := prev
  obtain ⟨t,uv,_⟩ := am_total w ru v
  obtain ⟨_,zt,_⟩ := am_total w (ad_axis w zu) t
  obtain ⟨p,uk,_⟩ := am_total w ru k
  obtain ⟨q,vj,_⟩ := am_total w rv j
  have first := ag_distrib w gk ug (packet_commute w zv uv zt) uk
  have second := ag_distrib w hj vh (packet_commute w zu (aq_comm w uv rv) zt) vj
  have shear := an_swap w (az_rotate w (an_swap w old) second first)
  obtain ⟨_,np,_⟩ := am_total w (ad_axis w nd) p
  obtain ⟨_,nq,_⟩ := am_total w (ad_axis w nd) q
  have scaled := ag_distrib w shear nq nd np
  have rj := an_sum_axis w rh (am_closed w zu ru) hj
  have rk := an_sum_axis w rg (am_closed w zv rv) gk
  obtain ⟨_,jk,_⟩ := am_total w rj k
  obtain ⟨_,xk,_⟩ := am_total w (an_sum_axis w (am_closed w nu ru) rj nj) k
  obtain ⟨_,yj,_⟩ := am_total w (an_sum_axis w (am_closed w nv rv) rk nk) j
  have left := ad_right w (an_group w) nj (am_compose w nu uk np) jk xk
  have right := ad_right w (an_group w) nk (am_compose w nv vj nq) (aq_comm w jk rk) yj
  exact ⟨_,_,xk,yj,an_swap w (az_rotate w (an_swap w scaled) right left)⟩

#print axioms area_unique
#print axioms area_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
