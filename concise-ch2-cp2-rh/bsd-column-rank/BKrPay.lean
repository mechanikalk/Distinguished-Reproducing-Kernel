import BKrSame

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
variable {E₀ : X → Prop}

variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- The earlier saving gives the other side of the same box here.
    Add the actual omitted reading at the next layer. -/
theorem bkr_pay (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (as' : IntrinsicSum Q a e s)
    (hd : rc_count Q e o d) (hy : Whole Q e o y) (hv : rc_count Q e o v)
    (save : ∀ x z, am_mul Q e o s y x → am_mul Q e o a d z → Box Q e o x z)
    (hl : rc_count Q e o l) (Nl : CountDvd Q e o N l) :
    ∃ u, BKrPay Q e o l N d y v u ∧ rc_count Q e o u := by
  have grp := an_group w
  have hs := rc_succ ha as'
  obtain ⟨x,sy,_⟩ := am_total w (cd_axis w hs) y
  obtain ⟨z,_,ad⟩ := cd_mul w ha hd
  obtain ⟨b,_,sd⟩ := cd_mul w hs hd
  have zd := ad_right w grp as' ad am_one_left sd
  have box := be_drop w hs (roc_live w ha as') hd hy sy sd
    (be_extent w ⟨d,hd,zd⟩ (save x z sy ad))
  obtain ⟨i,yi⟩ := grp.reversible.onto y o
  obtain ⟨j,hj,ij⟩ := bk_upper w (be_neg w yi box)
  have dy := an_swap w (az_rotate w yi ij (grp.reversible.toProbeSum.zero (ra_origin w) j).1)
  obtain ⟨g,jv⟩ := grp.reversible.toProbeSum.total j v
  have hg := count_add w hj hv jv
  obtain ⟨q,hq,Nq⟩ := Nl
  obtain ⟨u,hu,qu⟩ := cd_mul w hq hg
  obtain ⟨t,_,lt⟩ := cd_mul w hl hg
  exact ⟨u,⟨j,g,t,dy,jv,lt,bhc_assoc w Nq qu lt⟩,hu⟩

theorem bkr_omit (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hr : CountPrime Q e o r) (cut : CountDvd Q e o r h)
    (rb : rpow_at Q e o r k b) (bv : BODiv Q e o G b v) :
    rc_count Q e o v := by
  obtain ⟨j,ij⟩ := (an_group w).reversible.toProbeSum.total i e
  have pass := bo_more path ij
  obtain ⟨d,_,bd⟩ := cd_mul w hr.1 (bmo_count w hr.1 rb)
  have out := (bo_layer w (bu_reading w hA hB mask).1 pass).2
  obtain ⟨z,dz⟩ := out.1 d (count_mul w hr.1 (bmo_count w hr.1 rb) bd)
    (aq_live w bd hr.2.1 (bmo_live w hr.2.1 rb))
  exact (bpy_column w hA hB mask hr cut pass rb bd bv dz).1

#print axioms bkr_pay
#print axioms bkr_omit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
