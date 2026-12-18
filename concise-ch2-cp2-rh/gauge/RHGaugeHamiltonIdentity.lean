import RHGaugeHamiltonSkew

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
variable {U V W Z : X × X}
variable {A : (X × X) → (X × X) → Prop}

/-- For the moment μ = i H(A S,S)/H(S,S), the first coefficient in
    direction j is ε ω(X_A,j). The ratio is independent of the overall
    sign chosen for H, whereas the metric readout carries that sign. -/
theorem gauge_hamilton_identity (w : rw_marked Q e o f M D P)
    (sk : GaugeSkew Q e o sign A) (jet : GaugeHamiltonJet Q e o sign i A x u j m p)
    (omega : PolarConnectionOmega Q e o sign x u j i v) : hs_sign Q o sign v p := by
  obtain ⟨V,W,d,a,r,t,b,c,g,h,k,l,y,n,av,aw,field,base,pd,vs,rd',ir,ws,vj,bc,
    jx,xj,hk,dt,rl,yn,it⟩ := jet
  obtain ⟨α,β,δ,_,gu,gj,bd,id'⟩ := omega
  obtain ⟨C,ac⟩ := hs_sign_total w sign α
  obtain ⟨E,be⟩ := hs_sign_total w sign β
  have ce := hs_sign_star w (tangent_adjoint w gu gj) ac be
  have rd := hs_axis w base
  obtain ⟨_,dc,_⟩ := am_total w rd C
  obtain ⟨_,de,_⟩ := am_total w rd E
  have star := ac_star_product w (hs_adjoint w base base) ce dc de
  obtain ⟨_,rh,_⟩ := am_total w (ad_axis w rd') h
  obtain ⟨_,rk,_⟩ := am_total w (ad_axis w rd') k
  have sum := ag_distrib w hk rh rk rl
  have adj := polar_connection_adjoint w jx xj
  have sj := hs_swap w (polar_connection_probe w xj) (am_star_rev w adj)
  have one := gauge_hamilton_split w base pd field vs rd' sj vj gu ac dc rh
  have two := gauge_hamilton_reverse w sk av aw base pd vs rd' ws vj adj star rh rk one
  have result := gauge_hamilton_cancel w one two bc sum yn
  obtain ⟨z,et⟩ := (an_group w).reversible.toProbeSum.total E t
  obtain ⟨_,dz,_⟩ := am_total w rd z
  have eq := (an_group w).single (ag_distrib w et de dt dz) (an_swap w result)
  have EC := (ag_rows w am_refl am_refl ((am_cancel w pd.2 dz dc).mpr eq)).mp et
  obtain ⟨_,sg⟩ := hs_sign_total w sign δ
  have same := (an_group w).cancel ((trace_sign_sum w be sg bd).mpr ac) EC am_refl
  exact hs_sign_scale w sg id' (am_move w it am_refl (am_rev same) am_refl)

/-- With the unsigned equation of the manuscript, the ball case
    coincides exactly where the contracted form vanishes. -/
theorem gauge_hamilton_ball_iff (w : rw_marked Q e o f M D P)
    (sk : GaugeSkew Q e o false A) (jet : GaugeHamiltonJet Q e o false i A x u j m p)
    (omega : PolarConnectionOmega Q e o false x u j i v) :
    SameRow Q v p ↔ SameRow Q v o := by
  have vp : IntrinsicSum Q v p o := gauge_hamilton_identity w sk jet omega
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  constructor
  · intro eq
    exact ri_half_unique w ((ag_rows w am_refl (am_rev eq) am_refl).mp vp) (zero o).1 am_refl
  intro eq
  have po := (an_group w).cancel ((ag_rows w eq am_refl am_refl).mp vp) (zero o).1 am_refl
  exact am_trans eq (am_rev po)

#print axioms gauge_hamilton_identity
#print axioms gauge_hamilton_ball_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
