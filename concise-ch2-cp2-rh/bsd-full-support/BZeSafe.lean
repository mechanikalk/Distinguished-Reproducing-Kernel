import BZdModel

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
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- For u+1=q the comparison j u^j ≤ u q^j pays for both
    delays at q and q² when j ≥ q³. -/
theorem bze_trace_safe (w : rw_marked Q e o f M D P)
    (hq : rc_count Q e o q) (nq : ¬ SameRow Q q o)
    (hu : rc_count Q e o u) (ue : IntrinsicSum Q u e q)
    (hs : rc_count Q e o s) (sj : IntrinsicSum Q s e j)
    (qq : am_mul Q e o q q t) (qt : am_mul Q e o q t r)
    (large : Within Q e o r j) :
    BZcSafe Q e o j s u q e ∧ BZcSafe Q e o j s u t q := by
  have hj := rc_succ hs sj
  obtain ⟨x,ux,hx⟩ := bmo_pow w hu hj
  obtain ⟨y,qy,hy⟩ := bmo_pow w hq hj
  obtain ⟨v,qv,hv⟩ := bmo_pow w hq hs
  have qy' := (rpow_step w qv sj).mp qy
  obtain ⟨a,_,jx⟩ := cd_mul w hj hx
  obtain ⟨b,_,uy⟩ := cd_mul w hu hy
  have rise := bic_rise w hu ue hj ux qy jx uy
  have ht := count_mul w hq hq qq
  obtain ⟨l,hl,tx⟩ := cd_mul w ht hx
  obtain ⟨m,_,ql⟩ := cd_mul w hq hl
  obtain ⟨n,_,qn⟩ := cd_mul w hq hy
  have rx := am_compose w qt tx ql
  have ma := be_mono w hx large (aq_comm w rx (cd_axis w hx)) (aq_comm w jx (cd_axis w hx))
  have bn := be_mono w hy ⟨e,count_one w,ue⟩ (aq_comm w uy (cd_axis w hy))
    (aq_comm w qn (cd_axis w hy))
  have ly := be_order w hq nq hl hy ql qn (within_trans w ma (within_trans w rise bn))
  obtain ⟨k,hk,qx⟩ := cd_mul w hq hx
  have kv := be_order w hq nq hk hv (bhc_assoc w qq qx tx) qy' ly
  have xk := be_mono w hx (be_pos w hq nq) (am_one_right w (cd_axis w hx))
    (aq_comm w qx (cd_axis w hx))
  refine ⟨⟨u,x,v,am_one_right w (cd_axis w hu),ux,qv,within_trans w xk kv⟩,?_⟩
  obtain ⟨c,_,uq⟩ := cd_mul w hu hq
  obtain ⟨d,_,kv'⟩ := cd_mul w hk hv
  obtain ⟨z,_,vv⟩ := cd_mul w hv hv
  have xy := bhc_assoc w (aq_comm w qx (cd_axis w hx)) qy' kv'
  exact ⟨c,d,z,uq,(rpow_product w uq ux qy).mpr xy,(rpow_product w qq qv qv).mpr vv,
    be_mono w hv kv (aq_comm w kv' (cd_axis w hv)) vv⟩

#print axioms bze_trace_safe
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
