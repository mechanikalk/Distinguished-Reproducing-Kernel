import BYdPeak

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

/-- The same large coefficient works for all positive spacings.
    The signed double total is unbounded on every tail, even for
    spacing one and at depth zero. -/
theorem byd_stride (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hb : rc_count Q e o b) (hk : rc_count Q e o k) :
    ∀ p, rc_count Q e o p → ¬ SameRow Q p o →
      ∃ a y, rc_count Q e o a ∧ ¬ SameRow Q a o ∧ Within Q e o b a ∧
        BKAt Q e o G a p y ∧ ¬ Box Q e o y k := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨r,kk⟩ := plus k k
  obtain ⟨s,rr⟩ := plus r r
  have hr := count_add w hk hk kk
  obtain ⟨c,bc⟩ := plus b e
  obtain ⟨d,cd⟩ := plus c e
  obtain ⟨j,dj⟩ := plus d e
  have hj := rc_succ (rc_succ (rc_succ hb bc) cd) dj
  obtain ⟨q,_,_,_,⟨u,hu,_,ju⟩,n,x,hn,qn,_,nx,big⟩ :=
    bv_witness w (bv_join w (bce_after w hj) (byd_pair w hA hB mask nh path (count_add w hr hr rr)))
  have jn := within_trans w ⟨u,hu,ju⟩ qn
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  intro p hp np
  obtain ⟨m,_,pm⟩ := cd_mul w hp hn
  have nm := be_mono w hn (be_pos w hp np) (am_one_right w (cd_axis w hn))
    (aq_comm w pm (cd_axis w hn))
  exact byd_peak w (bk_stride w data hp np) hk kk rr hb bc cd dj
    (within_trans w jn nm) (.inl ⟨n,hn,pm,nx⟩) big

#print axioms byd_stride
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
