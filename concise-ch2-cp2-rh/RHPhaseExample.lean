import RHPhaseWitness
import RHGramTriangle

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

/-- Keep the three given pair moduli and the actual live cyclic phase
    when reading the determinant in the compact affine chart. -/
theorem phase_read (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (xy : GramCross Q e o true (e,x) (e,y) (e,y) (e,x) a)
    (yz : GramCross Q e o true (e,y) (e,z) (e,z) (e,y) b)
    (zx : GramCross Q e o true (e,z) (e,x) (e,x) (e,z) c)
    (cycle : CycleTriangle Q e o true (e,x) (e,y) (e,z) r) :
    ∃ d, GramTriangle Q e o true (e,x) (e,y) (e,z) a b c r d := by
  have live (u : X) : ¬ hs_form Q e o true (e,u) (e,u) o :=
    fun h => am_one_live w ((hs_anisotropic w).mp h).1
  obtain ⟨i,j,k,l,d,data⟩ := gram_triangle_total w (A:=(e,x)) (B:=(e,y)) (C:=(e,z))
    true am_unit am_unit am_unit (live x) (live y) (live z)
  have h := ((gram_loop_cycle w).mp cycle).1
  obtain ⟨_,_,_,_,_,_,zt,_,mt⟩ := cycle
  have ia := gram_unique w pin data.1 xy
  have jb := gram_unique w pin data.2.1 yz
  have kc := gram_unique w pin data.2.2.1 zx
  have lr : l = r := pin (rw_exact pin (am_closed w mt (cycle_edge_live w zt).1))
    (gram_loop_single w data.2.2.2.1 h)
  subst i
  subst j
  subst k
  subst l
  exact ⟨d,data⟩

/-- Two triangles in a single compact chart have the same three pair
    moduli, different doubled real phases and different determinants. -/
theorem phase_example (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e) :
    ∃ x y z a b c r s d t i j,
      GramTriangle Q e o true (e,o) (e,x) (e,y) a b c r d ∧
      GramTriangle Q e o true (e,o) (e,x) (e,z) a b c s t ∧
      am_star Q e o r r ∧ am_star Q e o s s ∧ IntrinsicSum Q r s o ∧
      IntrinsicSum Q r r i ∧ IntrinsicSum Q s s j ∧
      ¬ SameRow Q i j ∧ ¬ SameRow Q d t := by
  obtain ⟨x,y,z,a,b,c,r,s,ox,xy,xz,yo,zo,first,second,rr,ss,rs,ne⟩ := phase_witness w
  obtain ⟨d,left⟩ := phase_read w pin ox xy yo first
  obtain ⟨t,right⟩ := phase_read w pin ox xz zo second
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨i,ri⟩ := add r r
  obtain ⟨j,sj⟩ := add s s
  have gap : ¬ SameRow Q i j := fun eq => ne (ri_half_unique w ri sj eq)
  have cmp := gram_triangle_compare w left right am_refl am_refl am_refl rr ss ri sj
  exact ⟨x,y,z,a,b,c,r,s,d,t,i,j,left,right,rr,ss,rs,ri,sj,gap,fun eq => gap (cmp.mp eq)⟩

#print axioms phase_read
#print axioms phase_example
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
