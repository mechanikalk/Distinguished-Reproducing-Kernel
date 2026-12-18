import RHPolarConnectionLog

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

variable {sign : Bool}

theorem polar_connection_part_total (w : rw_marked Q e o f M D P)
    (ra : Aligned Q e a) : ∃ p, PolarConnectionPart Q e o a p := by
  obtain ⟨b,rb,ab,_⟩ := am_star_total w ra
  obtain ⟨c,bc⟩ := (an_group w).reversible.onto b a
  obtain ⟨_,ee⟩ := (an_group w).reversible.toProbeSum.total e e
  have r2 := an_sum_axis w am_unit am_unit ee
  obtain ⟨p,pt⟩ := ap_divide w r2 (az_diff_axis w rb ra bc) (ri_two_live w ee)
  exact ⟨p,b,c,ab,(ri_double w ee).mp (aq_comm w pt r2),bc⟩

theorem polar_connection_part_add (w : rw_marked Q e o f M D P)
    (h : PolarConnectionPart Q e o a p) (g : PolarConnectionPart Q e o b q)
    (ab : IntrinsicSum Q a b c) (pq : IntrinsicSum Q p q r) :
    PolarConnectionPart Q e o c r := by
  obtain ⟨i,k,ai,pp,ik⟩ := h
  obtain ⟨j,l,bj,qq,jl⟩ := g
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨m,ij⟩ := add i j
  obtain ⟨n,kl⟩ := add k l
  exact ⟨m,n,ap_star_add w ai bj ab ij,raq_medial w pp qq pq pq kl,
    raq_medial w ik jl ij kl ab⟩

/-- A difference of conjugates already equals its own skew part. -/
theorem polar_connection_part_difference (w : rw_marked Q e o f M D P)
    (ab : am_star Q e o a b) (at' : IntrinsicSum Q a t b) :
    PolarConnectionPart Q e o t t := by
  have group := an_group w
  have add := group.reversible.toProbeSum.total
  have zero := group.reversible.toProbeSum.zero (ra_origin w)
  have rt := az_diff_axis w (am_star_axis w ab) (am_star_axis w (am_star_rev w ab)) at'
  obtain ⟨s,_,ts,_⟩ := am_star_total w rt
  obtain ⟨_,bs⟩ := add b s
  have eq := am_star_congr w (ap_star_add w ab ts at' bs) (am_star_rev w ab) am_refl
  obtain ⟨_,sum⟩ := add t s
  have eq0 := group.cancel (az_rotate w at' sum bs) (zero a).2 eq
  have st := an_swap w ((ag_rows w am_refl am_refl eq0).mp sum)
  obtain ⟨c,tt⟩ := add t t
  exact ⟨s,c,ts,tt,az_rotate w st tt (zero t).1⟩

/-- Exterior derivative on constant directions u,j. Differentiate
    α(j) along u and subtract the change of α(u) along j. Each
    coefficient is read by the same skew projection as in the lift. -/
def PolarConnectionCurvature (Q : X → X → Prop) (e o : X) (sign : Bool) (x u j z : X) :=
  ∃ q k r s m n,
    PolarConnectionLog Q e o sign x u q ∧ PolarConnectionLog Q e o sign x j k ∧
    PolarConnectionChange Q e o sign x u j q r ∧ PolarConnectionChange Q e o sign x j u k s ∧
    PolarConnectionPart Q e o r m ∧ PolarConnectionPart Q e o s n ∧ IntrinsicSum Q m z n

theorem polar_connection_change_axis (w : rw_marked Q e o f M D P)
    (lq : PolarConnectionLog Q e o sign x u q) (change : PolarConnectionChange Q e o sign x u j q r) :
    Aligned Q e r := by
  have rq := polar_connection_log_axis w lq
  obtain ⟨_,_,base,pd,_,_⟩ := lq
  obtain ⟨_,_,_,_,_,_,_,base',_,_,_,dr,cq,uj,mn⟩ := change
  have live := fun eq => pd.2 (am_trans (hs_unique w base base') eq)
  have rn := am_closed w cq rq
  have rm := az_diff_axis w rn (signed_axis w uj) (an_swap w mn)
  obtain ⟨_,vd⟩ := ap_divide w (ad_axis w dr) rm live
  exact am_along (ad_axis w vd) ((am_cancel w live (aq_comm w vd (ad_axis w dr)) dr).mpr am_refl)

theorem polar_connection_curvature_total (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o sign e x e x d) (pd : ro_positive Q e o d) (u j : X) :
    ∃ z, PolarConnectionCurvature Q e o sign x u j z := by
  obtain ⟨q,lq⟩ := polar_connection_log_total w base pd u
  obtain ⟨k,lk⟩ := polar_connection_log_total w base pd j
  obtain ⟨r,ch⟩ := polar_connection_change_total w lq j
  obtain ⟨s,ck⟩ := polar_connection_change_total w lk u
  obtain ⟨m,rm⟩ := polar_connection_part_total w (polar_connection_change_axis w lq ch)
  obtain ⟨n,sn⟩ := polar_connection_part_total w (polar_connection_change_axis w lk ck)
  obtain ⟨z,mz⟩ := (an_group w).reversible.onto m n
  exact ⟨z,q,k,r,s,m,n,lq,lk,ch,ck,rm,sn,mz⟩

/-- The symmetric product of the two logarithmic derivatives cancels.
    In the signed tangent pairing this gives ε g(u,j) + F = ε g(j,u). -/
theorem polar_connection_exterior (w : rw_marked Q e o f M D P)
    (curv : PolarConnectionCurvature Q e o sign x u j z)
    (gu : TangentPair Q e o sign x x u j a) (gj : TangentPair Q e o sign x x j u b)
    (ac : hs_sign Q o sign a c) (bd : hs_sign Q o sign b d) :
    IntrinsicSum Q c z d := by
  obtain ⟨q,k,r,s,m,n,lq,lk,ch,ck,rm,sn,mz⟩ := curv
  obtain ⟨h,kq,_⟩ := am_total w (polar_connection_log_axis w lk) q
  have rh := polar_connection_change w lq lk kq ch gu ac
  have sh := polar_connection_change w lk lq (aq_comm w kq (polar_connection_log_axis w lq)) ck gj bd
  obtain ⟨t,ct⟩ := (an_group w).reversible.onto c d
  have tt := polar_connection_part_difference w (hs_sign_star w (tangent_adjoint w gu gj) ac bd) ct
  obtain ⟨_,rt⟩ := (an_group w).reversible.toProbeSum.total r t
  have eq := (an_group w).cancel (az_rotate w (an_swap w rh) rt ct) (an_swap w sh) am_refl
  obtain ⟨_,mt⟩ := (an_group w).reversible.toProbeSum.total m t
  have part := polar_connection_part_add w rm tt ((ag_rows w am_refl am_refl eq).mp rt) mt
  have tz := (an_group w).cancel mt mz (polar_connection_part_unique w part sn)
  exact (ag_rows w am_refl tz am_refl).mp ct

#print axioms polar_connection_part_total
#print axioms polar_connection_part_add
#print axioms polar_connection_part_difference
#print axioms PolarConnectionCurvature
#print axioms polar_connection_change_axis
#print axioms polar_connection_curvature_total
#print axioms polar_connection_exterior
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
