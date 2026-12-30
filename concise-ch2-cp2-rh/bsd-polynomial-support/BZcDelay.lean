import BZcRoom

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
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

variable {a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ x₂ y₂ z₂ : X}
variable {F₄ G₄ H₄ : X → X → X → X → X → Prop}

variable {F₅ G₅ : X → X → X → X → X → X → Prop}

variable {C' D' t₁ s₁ i₁ j₁ u₁ v₁ : X}
variable {P₄ R₄ S₄ T₄ U₄ V₄ : X → X → X → X → X → Prop}

/-- At quotient zero the initial scan is empty. -/
theorem bzc_empty (w : rw_marked Q e o f M D P)
    (hs : rc_count Q e o s) (sj : IntrinsicSum Q s e j)
    (hc : rc_count Q e o c) (hq : rc_count Q e o q)
    (qo : SameRow Q q o) (obs : BOScan Q e o F o q x) :
    BZcSize Q e o j s c q x := by
  have ho : rc_count Q e o o := rc_null am_refl
  have xo : SameRow Q x o := by
    rcases bo_cases obs with h|⟨a,_,ha,_,aq,_⟩
    · exact h.2
    exact (roc_live w ha aq qo).elim
  obtain ⟨v,qv,hv⟩ := bmo_pow w hq hs
  obtain ⟨z,hz,cv⟩ := cd_mul w hc hv
  obtain ⟨a,oa,_⟩ := bmo_pow w ho hs
  exact ⟨o,o,v,z,ho,bo_box w (am_rev xo) (be_self w ho),rpow_succ oa sj am_zero_left,
    qv,cv,byn_zero w hz⟩

/-- Multiplication of the observed first sum and of its envelope use
    the same quotient. There is no estimate on the rounding error. -/
theorem bzc_delay (w : rw_marked Q e o f M D P)
    (hs : rc_count Q e o s)
    (hu : rc_count Q e o u) (hc : rc_count Q e o c)
    (hd : rc_count Q e o d) (hb : rc_count Q e o b)
    (save : BZcSafe Q e o j s u d b)
    (hn : rc_count Q e o n) (hq : rc_count Q e o q)
    (dq : am_mul Q e o d q k) (kn : Within Q e o k n)
    (size : BZcSize Q e o j s c q x)
    (ab : Box Q e o a b) (ax : am_mul Q e o a x t) :
    BZcRoom Q e o j s u c n t := by
  obtain ⟨y,z,r,ub,yz,dr,zr⟩ := save
  obtain ⟨l,g,v,i,hl,xl,lg,qv,cv,gi⟩ := size
  have hy := count_mul w hu hb ub
  have hv := bmo_count w hq qv
  have hr := bmo_count w hd dr
  obtain ⟨m,hm,bl⟩ := cd_mul w hb hl
  obtain ⟨p,hp,um⟩ := cd_mul w hu hm
  have yl := am_compose w ub bl um
  obtain ⟨E,_,zg⟩ := cd_mul w (bmo_count w hy yz) (bmo_count w hl lg)
  obtain ⟨J,_,ri⟩ := cd_mul w hr (count_mul w hc hv cv)
  obtain ⟨A,_,rv⟩ := cd_mul w hr hv
  obtain ⟨B,_,rc⟩ := cd_mul w hr hc
  have cA := az_exchange w rc (aq_comm w rc (cd_axis w hc)) cv rv ri
  have kA := (rpow_product w dq dr qv).mpr rv
  obtain ⟨N,nN,hN⟩ := bmo_pow w hn hs
  obtain ⟨ρ,_,cN⟩ := cd_mul w hc hN
  have AN := bmo_mono w (count_mul w hd hq dq) hn kn kA nN
  exact ⟨m,p,hm,bq_box_mul w ab xl ax bl,um,p,E,N,ρ,hp,be_self w hp,
    (rpow_product w yl yz lg).mpr zg,nN,cN,
    within_trans w (bmo_mul w (bmo_count w hy yz) (count_mul w hc hv cv) zr gi zg ri)
      (be_mono w hc AN cA cN)⟩

theorem bzc_stride (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (hs : rc_count Q e o s) (sj : IntrinsicSum Q s e j)
    (hu : rc_count Q e o u) (hc : rc_count Q e o c)
    (hd : rc_count Q e o d) (ed : Smaller Q e o e d) (hb : rc_count Q e o b)
    (save : BZcSafe Q e o j s u d b)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (earlier : ∀ q, rc_count Q e o q → Smaller Q e o q n →
      ∀ y, ¬ SameRow Q q o → BOScan Q e o F o q y → BZcSize Q e o j s c q y)
    (obs : BOScan Q e o (BKStride Q e o F d) o n x)
    (ab : Box Q e o a b) (ax : am_mul Q e o a x t) :
    BZcRoom Q e o j s u c n t := by
  obtain ⟨q,k,hq,qn,dq,kn,read⟩ := bcr_quot w data hn nn hd ed obs
  refine bzc_delay w hs hu hc hd hb save hn hq dq kn ?_ ab ax
  rcases hs_row_cases w q o with qo|nq
  · exact bzc_empty w hs sj hc hq qo read
  exact earlier q hq qn x nq read

#print axioms bzc_empty
#print axioms bzc_delay
#print axioms bzc_stride
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
