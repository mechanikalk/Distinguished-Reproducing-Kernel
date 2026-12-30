import BYyChange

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
variable {L : X}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- A vanishing number of copies gives zero at every endpoint. Otherwise
    the same stride escapes every fixed bound, and its square scale
    detects fading at this precise depth. -/
theorem byy_growth (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) k G)
    (hp : CountPrime Q e o p) (hq : rc_count Q e o q)
    (copies : BYyCopies Q e o A B p k F G H q) :
    (BYyBounded Q e o (BYyChange Q e o A B p k F G H) ↔ SameRow Q q o) ∧
    (BYySmall Q e o (BYyChange Q e o A B p k F G H) ↔
      SameRow Q q o ∨ BOFades Q e o (BUCoeff Q e o A B h) k) := by
  have ho : rc_count Q e o o := rc_null am_refl
  rcases hs_row_cases w q o with qo|nq
  · have zero : ∀ n δ, rc_count Q e o n → ¬ SameRow Q n o →
        BYyChange Q e o A B p k F G H n δ → SameRow Q δ o := by
      intro n δ hn nn change
      obtain ⟨_,_,qy⟩ := (copies n δ hn nn).mp change
      exact (am_zero w qy).mpr (.inl qo)
    refine ⟨⟨fun _ => qo,fun _ => ⟨o,o,ho,ho,?_⟩⟩,⟨fun _ => .inl qo,?_⟩⟩
    · intro n δ hn nn _ change
      exact bo_box w (am_rev (zero n δ hn nn change)) (be_self w ho)
    intro _ m _ _
    refine ⟨o,ho,?_⟩
    intro n δ y z hn nn _ change md nnz
    have yo := (am_zero w md).mpr (.inr (zero n δ hn nn change))
    exact ⟨o,ho,⟨z,count_mul w hn hn nnz,
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) z).1⟩,.inl yo⟩
  have src := (bu_reading w hA hB mask).1
  have data := (bo_layer w src path).2
  have stride := bk_stride w data hp.1 hp.2.1
  refine ⟨⟨?_,fun qo => (nq qo).elim⟩,⟨?_,?_⟩⟩
  · rintro ⟨b,c,hb,hc,bound⟩
    obtain ⟨n,_,y,hn,nn,bn,_,atp,big⟩ := byd_late w hA hB mask nh path hp hb hc
    obtain ⟨δ,qy,_⟩ := am_total w (cd_axis w hq) y
    have change := (copies n δ hn nn).mpr ⟨y,atp,qy⟩
    exact (big (bsl_cancel w (.inl hq) nq (bo_signed w (bo_sum_data w stride) atp)
      hc qy (bound n δ hn nn bn change))).elim
  · intro small
    refine .inr ⟨G,path,bsl_stride w data hp.1 hp.2.1 ?_⟩
    intro m hm nm
    obtain ⟨b,hb,late⟩ := small m hm nm
    refine ⟨b,hb,?_⟩
    intro n y u z hn nn bn atp my nnz
    obtain ⟨δ,qy,_⟩ := am_total w (cd_axis w hq) y
    obtain ⟨v,md,_⟩ := am_total w (cd_axis w hm) δ
    have change := (copies n δ hn nn).mpr ⟨y,atp,qy⟩
    have hu := whole_mul w (.inl hm) (bo_signed w (bo_sum_data w stride) atp) my
    exact bsl_cancel w (.inl hq) nq hu (count_mul w hn hn nnz)
      (packet_commute w my qy md) (late n δ v z hn nn bn change md nnz)
  intro either m hm nm
  have thin := (bo_replace w src src (fun a _ _ ha na => src.2.2 a a _ _ ha na am_refl)
    path am_refl).mp (either.resolve_left nq)
  obtain ⟨l,hl,mq⟩ := cd_mul w hm hq
  obtain ⟨b,hb,late⟩ := be_forward_stride w data hp.1 hp.2.1 thin l hl (aq_live w mq nm nq)
  refine ⟨b,hb,?_⟩
  intro n δ u z hn nn bn change md nnz
  obtain ⟨y,atp,qy⟩ := (copies n δ hn nn).mp change
  exact late n y u z hn nn bn atp (am_compose w mq qy md) nnz

#print axioms byy_growth
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
