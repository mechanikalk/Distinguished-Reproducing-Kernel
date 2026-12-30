import RHCyclic
import RHCubeFormula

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
variable {g h : X}

/-- With p = n + z + 1, q = m + z + 1 and r = l + z + 1, the
    trace T satisfies T + (n*r + m*p + l*q) = r*(q*p). -/
def TripleTrace (Q : X → X → Prop) (e o n m l z T : X) : Prop :=
  ∃ a p b q c r d s v j k u g,
    IntrinsicSum Q n z a ∧ IntrinsicSum Q a e p ∧
    IntrinsicSum Q m z b ∧ IntrinsicSum Q b e q ∧
    IntrinsicSum Q l z c ∧ IntrinsicSum Q c e r ∧
    am_mul Q e o n r d ∧ am_mul Q e o m p s ∧ am_mul Q e o l q v ∧
    IntrinsicSum Q d s j ∧ IntrinsicSum Q j v k ∧
    am_mul Q e o q p u ∧ am_mul Q e o r u g ∧ IntrinsicSum Q T k g

/-- Rotate all three terms together and retain the very same trace name. -/
theorem triple_rotate (w : rw_marked Q e o f M D P)
    (rn : Aligned Q e n) (rm : Aligned Q e m) (rl : Aligned Q e l) (rz : Aligned Q e z)
    (h : TripleTrace Q e o n m l z t) : TripleTrace Q e o m l n z t := by
  obtain ⟨a,p,b,q,c,r,d,s,v,j,k,u,g,nz,ae,mz,be,lz,ce,nr,mp,lq,ds,jv,qp,ru,tk⟩ := h
  have rp := an_sum_axis w (an_sum_axis w rn rz nz) am_unit ae
  have rq := an_sum_axis w (an_sum_axis w rm rz mz) am_unit be
  have rr := an_sum_axis w (an_sum_axis w rl rz lz) am_unit ce
  obtain ⟨i,_,sv,_⟩ := ah_sum w (am_closed w mp rp) (am_closed w lq rq)
  obtain ⟨x,rx,_⟩ := am_total w rr q
  have px := packet_commute w rx (aq_comm w qp rp) ru
  exact ⟨b,q,c,r,a,p,s,v,d,i,k,x,g,mz,be,lz,ce,nz,ae,mp,lq,nr,
    sv,an_swap w (az_rotate w ds sv jv),rx,px,tk⟩

/-- Reversing the last two steps changes the individual cyclic terms.
    Their sum has the same row and the product can be formed in either order. -/
theorem triple_flip (w : rw_marked Q e o f M D P)
    (rn : Aligned Q e n) (rm : Aligned Q e m) (rl : Aligned Q e l) (rz : Aligned Q e z)
    (h : TripleTrace Q e o n m l z t) : TripleTrace Q e o n l m z t := by
  obtain ⟨a,p,b,q,c,r,d,s,v,j,k,u,g,nz,ae,mz,be,lz,ce,nr,mp,lq,ds,jv,qp,ru,tk⟩ := h
  obtain ⟨x,nq,_⟩ := am_total w rn q
  obtain ⟨y,lp,_⟩ := am_total w rl p
  obtain ⟨i,mr,_⟩ := am_total w rm r
  have sums := (an_group w).reversible.toProbeSum.total
  obtain ⟨j',xy⟩ := sums x y
  obtain ⟨k',ji⟩ := sums j' i
  have same := cyclic_flip w nz ae mz be lz ce nr mp lq nq lp mr ds jv xy ji
  have rr := an_sum_axis w (an_sum_axis w rl rz lz) am_unit ce
  obtain ⟨u',rp,_⟩ := am_total w rr p
  exact ⟨a,p,c,r,b,q,x,y,i,j',k',u',g,nz,ae,lz,ce,mz,be,nq,lp,mr,
    xy,ji,rp,packet_commute w rp qp ru,(ag_rows w am_refl same am_refl).mp tk⟩

#print axioms TripleTrace
#print axioms triple_rotate
#print axioms triple_flip
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
