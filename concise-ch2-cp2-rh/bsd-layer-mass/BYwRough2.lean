import BYwRough1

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

/-- A negative entry is equivalent to a quadratic lower bound on
    cancellation at every sufficiently large endpoint. At a chosen
    multiple N = d² g i the integral slope i persists up to n ≤ 4N. -/
theorem byw_rough_loss (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (unit : G e e) (fac : BBFactors Q e o G)
    (bound : ∀ d, rc_count Q e o d → ¬ SameRow Q d o →
      BYqTail Q e o (BSpRough Q e o d G)) :
    (∃ d x, rc_count Q e o d ∧ ¬ SameRow Q d o ∧ G d x ∧ Smaller Q e o x o) ↔
      BYqBoth Q e o G := by
  have plus := (an_group w).reversible.toProbeSum.total
  constructor
  · rintro ⟨d,x,hd,nd,dx,neg⟩
    obtain ⟨_,_,_,b,_,g,_,hb,nb,_,_,hg,ng,_,tail⟩ := bound d hd nd
    obtain ⟨u,hu,dg⟩ := cd_mul w hd hg
    have nu := aq_live w dg nd ng
    obtain ⟨v,hv,du⟩ := cd_mul w hd hu
    have nv := aq_live w du nd nu
    obtain ⟨B₀,hB₀,vb⟩ := cd_mul w hv hb
    have nB₀ := aq_live w vb nv nb
    obtain ⟨p,two⟩ := plus e e
    have hp := rc_succ (count_one w) two
    have np := ri_two_live w two
    obtain ⟨q,hq,four⟩ := cd_mul w hp hp
    obtain ⟨k,hk,qv⟩ := cd_mul w hq hv
    refine ⟨k,B₀,hk,aq_live w qv (aq_live w four np np) nv,hB₀,nB₀,?_⟩
    intro n a y c hn bn loss
    obtain ⟨r,R₀,N,l,hr,nr,rr,base,Nn,qN,nl⟩ := byq_tail_scale w two four hB₀ nB₀ hn bn
    obtain ⟨i,hi,br⟩ := cd_mul w hb (count_mul w hr hr rr)
    have ni := aq_live w br nb (aq_live w rr nr nr)
    have vi := bhc_assoc w vb br base
    obtain ⟨m,hm,ui⟩ := cd_mul w hu hi
    have nm := aq_live w ui nu ni
    have dm := bhc_assoc w du ui vi
    have hN := count_mul w hd hm dm
    have nN := aq_live w dm nd nm
    have nn : ¬ SameRow Q n o := by
      obtain ⟨t,ht,Nt⟩ := Nn
      intro no
      exact nN (ro_proper w (roc_nonnegative w hN) (roc_nonnegative w ht)
        ((ag_rows w am_refl am_refl no).mp Nt)).1
    have bi := divisor_within w hb ni ⟨R₀,count_mul w hr hr rr,br⟩
    have im := divisor_within w hi nm ⟨u,hu,aq_comm w ui (cd_axis w hi)⟩
    have rough := bmag_size_data w (bsp_rough_data w data hd nd)
    obtain ⟨Y₀,cost⟩ := bo_exists w (bo_sum_data w rough) (rc_null am_refl) hm
    obtain ⟨z,t,mm,gy,zt⟩ := tail m Y₀ hm (within_trans w bi im) cost
    obtain ⟨a₁,j,c₁,old⟩ := bcl_exact w data hN nN
    obtain ⟨s,_,iN⟩ := cd_mul w hi hN
    have slope := byw_rough_slope w data unit fac hd nd dx neg hg ng hi hm nm dg ui dm cost mm gy zt old iN
    obtain ⟨j₁,_,ij⟩ := cd_mul w hi hn
    have jc := byw_rough_rate w data hi hN nN hn nn Nn old loss iN ij slope
    obtain ⟨z₁,_,sq⟩ := cd_mul w hn hn
    obtain ⟨T₀,_,kc⟩ := cd_mul w hk loss.2.2.1
    obtain ⟨L₀,hL,Nm⟩ := cd_mul w hN hn
    obtain ⟨V₀,_,qL⟩ := cd_mul w hq hL
    have lk := am_compose w qv (bhc_assoc w vi ij Nm) qL
    have ln := am_compose w qN Nm qL
    exact ⟨z₁,T₀,sq,kc,within_trans w (be_mono w hn nl sq (aq_comm w ln (cd_axis w hn)))
      (be_mono w hk jc lk kc)⟩
  rintro ⟨k,b,_,_,hb,nb,tail⟩
  obtain ⟨a,x,c,loss⟩ := bcl_exact w data hb nb
  obtain ⟨z,t,sq,kc,i,hi,zi⟩ := tail b a x c hb (bo_inside w) loss
  have nc : ¬ SameRow Q c o := fun co => aq_live w sq nb nb
    (ro_proper w (roc_nonnegative w (count_mul w hb hb sq)) (roc_nonnegative w hi)
      ((ag_rows w am_refl am_refl ((am_zero w kc).mpr (.inr co))).mp zi)).1
  obtain ⟨d,y,hd,nd,_,dy,neg⟩ := bmd_extract_cut w data hb nb loss nc
  exact ⟨d,y,hd,nd,dy,neg⟩

#print axioms byw_rough_loss
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
