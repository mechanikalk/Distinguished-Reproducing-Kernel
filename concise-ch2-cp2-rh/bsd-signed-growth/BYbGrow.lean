import BYbFloor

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

/-- Iteration stays on the same row. The next starting cut is
    d times the successor of the preceding starting cut. -/
theorem byb_grow (w : rw_marked Q e o f M D P) {R₀ : Prop}
    (hβ : rc_count Q e o β) (nβ : ¬ SameRow Q β o)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (seed : BYbFloor Q e o F z β e R₀) (step : BYbDouble Q e o F d z β R₀)
    (hk : rc_count Q e o k) :
    ∃ J l, rc_count Q e o J ∧ ¬ SameRow Q J o ∧ Within Q e o β J ∧
      IntrinsicSum Q k e l ∧ BYbFloor Q e o F z J l R₀ := by
  refine rc_induct hk (fun i => ∃ J l, rc_count Q e o J ∧ ¬ SameRow Q J o ∧
    Within Q e o β J ∧ IntrinsicSum Q i e l ∧ BYbFloor Q e o F z J l R₀) ?_ ?_
  · intro i io
    exact ⟨β,e,hβ,nβ,bo_inside w,an_swap w ((rc_add_zero w io).mpr am_refl),seed⟩
  rintro k i hk ⟨J,l,hJ,nJ,βJ,kl,prev⟩ ki
  have hl := rc_succ hk kl
  obtain ⟨b,Jb⟩ := (an_group w).reversible.toProbeSum.total J e
  have hb := rc_succ hJ Jb
  obtain ⟨s,hs,db⟩ := cd_mul w hd hb
  have bs := be_mono w hb (be_pos w hd nd) (am_one_right w (cd_axis w hb))
    (aq_comm w db (cd_axis w hb))
  obtain ⟨p,ip⟩ := (an_group w).reversible.toProbeSum.total i e
  refine ⟨s,p,hs,aq_live w db nd (roc_live w hJ Jb),
    within_trans w βJ (within_trans w ⟨e,count_one w,Jb⟩ bs),ip,?_⟩
  intro n v x u r y hn sn nv read vv pu zx
  have hv := rc_succ hn nv
  have hu := count_mul w hv hv vv
  obtain ⟨t,_,lu⟩ := cd_mul w hl hu
  obtain ⟨g,tt⟩ := (an_group w).reversible.toProbeSum.total t t
  have rate : BYbRate Q e o F e z l b n R₀ :=
    byb_past w Jb (fun j hj _ v x u r y => prev j v x u r y hj)
  rcases step J b s n v l x u t y g hJ nJ βJ Jb db hn sn nv hl read vv lu zx tt rate with le|done
  case inr => exact .inr done
  obtain ⟨q,ll⟩ := (an_group w).reversible.toProbeSum.total l l
  have il : Within Q e o i l :=
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr ((an_group w).single ki kl)⟩
  have pq := bds_harmonic_add w il (be_pos w hl (roc_live w hk kl)) ip ll
  have ul := aq_comm w lu (cd_axis w hu)
  obtain ⟨a,_,uq⟩ := cd_mul w hu (count_add w hl hl ll)
  have ug := am_move w uq am_refl am_refl ((an_group w).single (ag_distrib w ll ul ul uq) tt)
  exact .inl (within_trans w (be_mono w hu pq (aq_comm w pu (cd_axis w hu))
    ug) le)

#print axioms byb_grow
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
