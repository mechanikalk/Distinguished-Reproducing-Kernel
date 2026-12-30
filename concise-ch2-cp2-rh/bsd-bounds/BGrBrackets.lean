import BGrBase

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f n d : X}

/-- Divide the gap after the first multiple. The remainder and its
    complement give the distances to consecutive multiples of d. -/
theorem bgr_brackets (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (dn : Within Q e o d n) :
    ∃ a b i j, rc_count Q e o a ∧ rc_count Q e o b ∧
      rc_count Q e o i ∧ rc_count Q e o j ∧ Within Q e o i d ∧ Within Q e o j d ∧
      IntrinsicSum Q a i n ∧ IntrinsicSum Q n j b ∧ CountDvd Q e o d a ∧ CountDvd Q e o d b := by
  obtain ⟨l,hl,dl⟩ := dn
  obtain ⟨q,z,i,j,hq,dq,zi,hi,hj,ij,_⟩ := count_remainder w hl hd nd
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨a,dz⟩ := plus d z
  obtain ⟨b,ad⟩ := plus a d
  have ai := defect_assoc w dz zi dl
  have nj := defect_assoc w ai ij ad
  have da := cd_add w (cd_self w hd) ⟨q,hq,dq⟩ dz
  exact ⟨a,b,i,j,count_add w hd (count_mul w hd hq dq) dz,count_add w hn hj nj,
    hi,hj,⟨j,hj,ij⟩,⟨i,hi,an_swap w ij⟩,ai,nj,da,cd_add w da (cd_self w hd) ad⟩

#print axioms bgr_brackets
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
