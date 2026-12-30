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
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

variable {a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ x₂ y₂ z₂ : X}
variable {F₄ G₄ H₄ : X → X → X → X → X → Prop}

variable {F₅ G₅ : X → X → X → X → X → X → Prop}

variable {C' D' t₁ s₁ i₁ j₁ u₁ v₁ : X}
variable {P₄ R₄ S₄ T₄ U₄ V₄ : X → X → X → X → X → Prop}


/-- At least twelve steps suffice for 3^j ≤ 4^(j−1).
    This pays for any delay of at least four, including 2². -/
theorem bze_safe (w : rw_marked Q e o f M D P)
    (hs : rc_count Q e o s) (sj : IntrinsicSum Q s e j)
    (ee : IntrinsicSum Q e e v) (ve : IntrinsicSum Q v e u)
    (uq : IntrinsicSum Q u e q) (ul : am_mul Q e o u q l)
    (lj : Within Q e o l j) (uj : rpow_at Q e o u j r)
    (hx : rc_count Q e o x) (qx : Within Q e o q x) :
    BZcSafe Q e o j s u x e := by
  have hv := rc_succ (count_one w) ee
  have hu := rc_succ hv ve
  have hq := rc_succ hu uq
  have hl := count_mul w hu hq ul
  have nl := aq_live w ul (roc_live w hv ve) (roc_live w hu uq)
  have hr := bmo_count w hu uj
  obtain ⟨z,qz,hz⟩ := bmo_pow w hq hs
  obtain ⟨y,hy,qy⟩ := cd_mul w hq hz
  obtain ⟨a,_,lr⟩ := cd_mul w hl hr
  obtain ⟨b,_,jr⟩ := cd_mul w (rc_succ hs sj) hr
  obtain ⟨c,_,uy⟩ := cd_mul w hu hy
  have ab := be_mono w hr lj (aq_comm w lr (cd_axis w hr)) (aq_comm w jr (cd_axis w hr))
  have bc := bic_rise w hu uq (rc_succ hs sj) uj (rpow_succ qz sj qy) jr uy
  have rz := be_order w hl nl hr hz lr (am_compose w ul qy uy) (within_trans w ab bc)
  obtain ⟨d,xd,_⟩ := bmo_pow w hx hs
  exact ⟨u,r,d,am_one_right w (cd_axis w hu),uj,xd,
    within_trans w rz (bmo_mono w hq hx qx qz xd)⟩

/-- Apply the same difference at a multiple of p. Off those multiples
    every observed term is on the zero row. -/
theorem bze_shift (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (out : BOData Q e o G) (hp : CountPrime Q e o p)
    (rel : BSpDiff Q e o p F G) :
    BSpDiff Q e o p (BKStride Q e o F p) (BKStride Q e o G p) := by
  intro n x y z hn nn first second old
  have diff : BGeRel Q e o e e F (BKStride Q e o F p) G := by
    intro i a b c r t hi ni ia ib ic ar bt
    exact (ag_rows w am_refl (am_congr w am_one_left bt am_refl am_refl)
      (am_congr w am_one_left ar am_refl am_refl)).mp (rel i a b c hi ni ia ib ic)
  exact bge_stride w data (bk_stride w data hp.1 hp.2.1) out hp diff
    n x y z x y hn nn first second old am_one_left am_one_left

#print axioms bze_safe
#print axioms bze_shift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
