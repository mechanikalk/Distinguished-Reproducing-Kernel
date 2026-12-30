import ThermalRemainder

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- Re-evaluate a measured step at an n-fold product of its input.
    This realizes the diagonal powers and their difference as a
    single WeightedStep with the same two counts a,b. -/
theorem thermal_composite (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (step : WeightedStep Q e o K L a b x y q R S V)
    (rn : rpow_at Q e o R n r) (sn : rpow_at Q e o S n s) (sw : IntrinsicSum Q s W r) :
    ∃ z i u d D', K x x d ∧ K z z D' ∧ rpow_at Q e o d n D' ∧
      WeightedStep Q e o K L a b z i u r s W := by
  obtain ⟨h,t,d,c,j,H,T,E,C,J,p,U,v,rx,ry,px,uy,_,hb,tb,db,cb,pb,pa,ve,vc,_⟩ := step
  have cn := rpow_count rn
  obtain ⟨z,h',t',d',c',j',p',rz,pz,hn,tn,dn,cc,pn⟩ := thermal_repeat w k' l' rx px cn
  obtain ⟨i,H',T',E',C',J',U',ri,ui,Hn,Tn,En,Cn,Un⟩ := thermal_repeat w k' l' ry uy cn
  obtain ⟨u,ut⟩ := ri.2.1
  obtain ⟨v',rv,vn,_⟩ := rpow_total w (rpow_axis w pa) cn
  have vr := (rpow_product w ve vn En).mp rn
  have vs := (rpow_product w vc vn Cn).mp sn
  obtain ⟨w',vw,_⟩ := am_total w rv J'
  have add := (thermal_coefficients w k' l' ri).2.2.2
  have eq := (an_group w).cancel (ag_distrib w add vs vw vr) sw am_refl
  exact ⟨z,i,u,d,d',rx.2.2.1,rz.2.2.1,dn,h',t',d',c',j',H',T',E',C',J',p',U',v',
    rz,ri,pz,ui,ut,thermal_exchange w hb hn Hn,thermal_exchange w tb tn Tn,
    thermal_exchange w db dn En,thermal_exchange w cb cc Cn,thermal_exchange w pb pn Un,
    thermal_exchange w pa pn vn,vr,vs,am_move w vw am_refl am_refl eq⟩

/-- Reading a step twice contributes V q in the upper component.
    Reading its product once with a fresh width contributes zero
    there. For a non-origin step no common balance pair can pass
    both tests. Neither component of the trial pair needs a sign. -/
theorem thermal_composite_defect (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    ∀ a b x y q R S V, ¬ SameRow Q a o → ¬ SameRow Q b o → ¬ SameRow Q x o →
      WeightedStep Q e o K L a b x y q R S V →
      ∃ z i u d D' r s W p, K x x d ∧ K z z D' ∧ am_mul Q e o d d D' ∧
        WeightedStep Q e o K L a b z i u r s W ∧
        am_mul Q e o R R r ∧ am_mul Q e o S S s ∧ IntrinsicSum Q s W r ∧
        am_mul Q e o q V p ∧ ¬ SameRow Q p o ∧
        ∀ B Z, StepBalance Q e o q R S V B Z →
          (∃ c v G, am_mul Q e o r Z c ∧ am_mul Q e o W B v ∧
            IntrinsicSum Q c v G ∧ IntrinsicSum Q p G Z) ∧
          ∀ t, ¬ StepBalance Q e o t r s W B Z := by
  intro a b x y q R S V na nb nx step
  obtain ⟨pq,ps,pv,sv,_⟩ := thermal_factors w k' l' na nb nx step
  have ar := am_star_axis w (ro_self w (ro_rise w ps.1 pv sv).1)
  have as' := am_star_axis w (ro_self w ps.1)
  obtain ⟨r,rr,_⟩ := am_total w ar R
  obtain ⟨s,ss,_⟩ := am_total w as' S
  obtain ⟨W,sw⟩ := (an_group w).reversible.onto s r
  obtain ⟨p,qp,_⟩ := am_total w (am_star_axis w (ro_self w pq.1)) V
  have np := (ro_times w pq pv qp).2
  obtain ⟨n,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have re := rpow_one w ar
  have se := rpow_one w as'
  have rn := rpow_succ re two rr
  have sn := rpow_succ se two ss
  obtain ⟨z,i,u,d,D',kd,kz,dn,next⟩ := thermal_composite w k' l' step rn sn sw
  have de := rpow_one w dn.1
  refine ⟨z,i,u,d,D',r,s,W,p,kd,kz,(rpow_add_iff w de de two).mp dn,next,rr,ss,sw,qp,np,?_⟩
  intro B Z bal
  obtain ⟨c,v,rz,vb,cv⟩ := bal.2
  have one : ShellGap Q e o R S B Z e Z := ⟨R,S,V,c,v,re,se,sv,rz,vb,cv⟩
  obtain ⟨G,gap,pg⟩ := thermal_gap_step w sv bal one two re se sv qp
  have single : ∀ c v Y, am_mul Q e o r Z c → am_mul Q e o W B v → IntrinsicSum Q c v Y →
      SameRow Q Y G :=
    fun c v Y rc wv cy => thermal_gap_unique w ⟨r,s,W,c,v,rn,sn,sw,rc,wv,cy⟩ gap
  constructor
  · obtain ⟨a',ra,_⟩ := am_total w (rpow_axis w rn) Z
    obtain ⟨b',wb,_⟩ := am_total w (az_diff_axis w (rpow_axis w sn) (rpow_axis w rn) sw) B
    obtain ⟨Y,ab⟩ := (an_group w).reversible.toProbeSum.total a' b'
    exact ⟨a',b',G,ra,wb,(ag_rows w am_refl am_refl (single _ _ _ ra wb ab)).mp ab,pg⟩
  rintro t ⟨_,a',b',ra,wb,ab⟩
  have zg := single _ _ _ ra wb ab
  have go : IntrinsicSum Q G o Z := (rc_add_zero w am_refl).mpr (am_rev zg)
  exact np ((an_group w).cancel (an_swap w pg) go am_refl)

#print axioms thermal_composite
#print axioms thermal_composite_defect
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
