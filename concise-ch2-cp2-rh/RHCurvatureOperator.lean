import RHConnectionChange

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

variable {K L : X → X → X → Prop} {g h : X}
variable {A B C E F G H I J S T U V W Y Z : X}
variable {R S : X → X → Prop} {sign : Bool} {N : X}

/-- Evaluate D G u + (φ(u)/D) x = u against the new direction. -/
theorem response_probed (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o sign e x e y d) (nd : ¬ SameRow Q d o)
    (h : FirstResponse Q e o sign x y u p) (pu : SignedProbe Q e o sign y u a)
    (id' : am_mul Q e o i d a)
    (jp : SignedProbe Q e o sign j p b) (jx : SignedProbe Q e o sign j x c)
    (ju : SignedProbe Q e o sign j u t)
    (db : am_mul Q e o d b k) (ci : am_mul Q e o c i l) : IntrinsicSum Q k l t := by
  have rd := hs_axis w base
  obtain ⟨z,dz⟩ := divide_vector w rd nd x
  obtain ⟨_,dp,_⟩ := am_total w rd p
  obtain ⟨_,ix,_⟩ := am_total w (ad_axis w id') x
  have sum := metric_chart w base dz ((response_iff w).mp h) pu dp (am_compose w id' dz ix)
  obtain ⟨_,kl⟩ := (an_group w).reversible.toProbeSum.total k l
  have val := signed_sum w (signed_scale w jp dp db)
    (signed_scale w jx ix (aq_comm w ci (ad_axis w ix))) sum kl
  exact (ag_rows w am_refl am_refl (signed_unique w val ju)).mp kl

/-- The combination uses signed probes of the two independent responses.
    Substitution in the defining coefficient equation proves it is the change. -/
theorem curvature_build (w : rw_marked Q e o f M D P)
    (gu : FirstResponse Q e o sign x y u p) (gv : FirstResponse Q e o sign x y v q)
    (jp : SignedProbe Q e o sign j p a) (jq : SignedProbe Q e o sign j q b)
    (r' : FrameSum Q e o v u a b r) : CurvatureStep Q e o sign x y u j v r := by
  obtain ⟨d,base⟩ := hs_total w sign am_unit am_unit x y
  have rd := hs_axis w base
  have nd := fun z => ((response_iff w).mp gu).1 ((hs_zero w base).mp z)
  obtain ⟨c,h⟩ := connection_total w base nd u v
  obtain ⟨m,pu⟩ := signed_total w sign y u
  obtain ⟨n,pv⟩ := signed_total w sign y v
  obtain ⟨i,id'⟩ := ap_divide w rd (signed_axis w pu) nd
  obtain ⟨k,kd⟩ := ap_divide w rd (signed_axis w pv) nd
  obtain ⟨z,jx⟩ := signed_total w sign j x
  obtain ⟨_,ju⟩ := signed_total w sign j u
  obtain ⟨_,jv⟩ := signed_total w sign j v
  have rz := signed_axis w jx
  obtain ⟨_,da,_⟩ := am_total w rd a
  obtain ⟨_,db,_⟩ := am_total w rd b
  obtain ⟨_,zi,_⟩ := am_total w rz i
  obtain ⟨_,zk,_⟩ := am_total w rz k
  obtain ⟨A,dr,_⟩ := am_total w rd r
  obtain ⟨B,zc,_⟩ := am_total w rz c
  obtain ⟨_,ab⟩ := (an_group w).reversible.toProbeSum.total A B
  exact ⟨d,c,z,A,B,_,base,h,jx,dr,zc,⟨_,_,ju,jv,blend_sum w
    (blend_scale w r' da db dr)
    (blend_scale w (connection_divide w base nd h pu pv id' kd) zi zk zc)
    (response_probed w base nd gu pu id' jp jx ju da zi)
    (response_probed w base nd gv pv kd jq jx jv db zk) ab⟩,ab⟩

theorem curvature_operator (w : rw_marked Q e o f M D P)
    (gu : FirstResponse Q e o sign x y u p) (gv : FirstResponse Q e o sign x y v q)
    (jp : SignedProbe Q e o sign j p a) (jq : SignedProbe Q e o sign j q b) :
    CurvatureStep Q e o sign x y u j v r ↔ FrameSum Q e o v u a b r := by
  refine ⟨?_,curvature_build w gu gv jp jq⟩
  intro h
  obtain ⟨_,g⟩ := frame_sum_total w (signed_axis w jp) (signed_axis w jq) v u
  exact blend_move w g am_refl am_refl (curvature_unique w (curvature_build w gu gv jp jq g) h)

/-- Conjugate the change by the response map. This is the endomorphism
    whose two diagonal entries are read in the first contraction. -/
def CurvatureImage (Q : X → X → Prop) (e o : X) (sign : Bool) (x y u j q s : X) :=
  ∃ v r, ChartBack Q e o sign x y q v ∧ CurvatureStep Q e o sign x y u j v r ∧
    FirstResponse Q e o sign x y r s

theorem curvature_rank (w : rw_marked Q e o f M D P)
    (gu : FirstResponse Q e o sign x y u p) :
    CurvatureImage Q e o sign x y u j q s ↔ RankShift Q e o sign j p q s := by
  have live := ((response_iff w).mp gu).1
  constructor
  · rintro ⟨v,r,back,h,g⟩
    have gv := (response_iff w).mpr ⟨live,back⟩
    obtain ⟨_,jp⟩ := signed_total w sign j p
    obtain ⟨_,jq⟩ := signed_total w sign j q
    have eq := (curvature_operator w gu gv jp jq).mp h
    obtain ⟨_,sum⟩ := frame_sum_total w (signed_axis w jp) (signed_axis w jq) q p
    have same := metric_unique w ((response_iff w).mp (response_linear w gv gu eq sum))
      ((response_iff w).mp g)
    exact ⟨_,_,jp,jq,blend_move w sum am_refl am_refl same⟩
  rintro ⟨a,b,jp,jq,sum⟩
  obtain ⟨v,back⟩ := back_total w sign x y q
  have gv := (response_iff w).mpr ⟨live,back⟩
  obtain ⟨r,g⟩ := frame_sum_total w (signed_axis w jp) (signed_axis w jq) v u
  exact ⟨v,r,back,curvature_build w gu gv jp jq g,response_linear w gv gu g sum⟩

#print axioms response_probed
#print axioms curvature_build
#print axioms curvature_operator
#print axioms CurvatureImage
#print axioms curvature_rank
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
