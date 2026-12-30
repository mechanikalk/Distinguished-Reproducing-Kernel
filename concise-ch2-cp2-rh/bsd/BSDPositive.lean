import BSDCoefficient
import CountField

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


/-- Follow both original columns, in every order. At a nonnegative
    squared shift the second diagonal stays positive, even at zero. -/
theorem bsd_positive (w : rw_marked Q e o f M D P) (pos : ro_real_square Q e o z)
    (val : HVCoefficient Q e o i z p c t) : ro_positive Q e o c := by
  obtain ⟨u,h,v,g,_,_,_,_,walk,ug,_⟩ := val
  suffices ro_real_square Q e o u ∧ ro_real_square Q e o h ∧
      ro_real_square Q e o v ∧ ro_positive Q e o g from ro_rise w this.1 this.2.2.2 ug
  refine walk (fun _ u h v g _ _ _ _ => ro_real_square Q e o u ∧ ro_real_square Q e o h ∧
    ro_real_square Q e o v ∧ ro_positive Q e o g) ⟨(ro_unit w).1,ro_zero,ro_zero,ro_unit w⟩ ?_
  rintro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨pu,ph,pv,pg⟩ _ _ norm
    ⟨⟨_,_,zu,hj,nu,bj⟩,_⟩ ⟨⟨_,_,zv,gk,nv,ck⟩,_⟩
  have pn := ro_diag w (norm_pair_axis w norm)
  have pj := ro_add w ph (ro_product w pos pu zu) hj
  have pk := ro_rise w (ro_product w pos pv zv) pg (an_swap w gk)
  exact ⟨ro_add w (ro_product w pn pu nu) pj bj,pj,
    ro_add w (ro_product w pn pv nv) pk.1 ck,pk⟩

/-- At a rational displacement no finite order can witness vanishing.
    Clearing to signed counts supplies self-adjointness. -/
theorem bsd_rational (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (rat : ZRational Q e o a)
    (trace : ProbeTrace Q e o K L i a p c) : ro_positive Q e o c := by
  obtain ⟨z,aa,_⟩ := am_total w (zr_axis w rat) a
  obtain ⟨_,val⟩ := (hv_trace w hi kc lc aa).mp trace
  exact bsd_positive w (rr_norm w (zr_real w rat) aa) val

#print axioms bsd_positive
#print axioms bsd_rational
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
