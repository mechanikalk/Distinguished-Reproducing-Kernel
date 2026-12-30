import BWsUpper2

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

/-- The finite cost is independent of the clearing and the endpoint.
    One additional copy of the clearing reserves room for the boundary. -/
theorem bws_upper_mass (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (thin : BOThin Q e o G)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) :
    ∃ c, rc_count Q e o c ∧
      ∀ n l u s x y t, rc_count Q e o l → BACovers Q e o n l →
        BOScan Q e o (BNpPart Q e o (BAOnes Q e) l) o n u →
        BOScan Q e o (BCnPart Q e o G l) o n s → am_mul Q e o m s x →
        am_mul Q e o c l y → IntrinsicSum Q u y t →
        rc_count Q e o t ∧ Within Q e o l t ∧ Box Q e o x t := by
  obtain ⟨b,hb,late⟩ := thin m hm nm
  obtain ⟨h,hh,early⟩ := bds_finite w (bo_sum_data w (bo_sum_data w data)) hb
  obtain ⟨a,ha,mh⟩ := cd_mul w hm hh
  obtain ⟨d,hd,ba⟩ := cd_mul w hb ha
  obtain ⟨c,dc⟩ := (an_group w).reversible.toProbeSum.total d e
  refine ⟨c,rc_succ hd dc,?_⟩
  intro n l u s x y t hl cover scan mass ms cl uy
  obtain ⟨E,hE,al⟩ := cd_mul w ha hl
  obtain ⟨i,p,T,_,_,ib,iE,up,small⟩ := bws_upper_scan w hb hl hm hE cover
    (fun i _ _ hi ni ib part mt => bws_upper_early w hi ni hl hm
      (fun v => early i v hi ni ib) part mt mh al)
    (fun i _ _ _ hi ni bi hy iy part mt => bws_upper_late w hi ni hm hy iy
      (fun v x s => late i v x s hi ni bi) part mt) mass scan ms
  obtain ⟨D,hD,dl⟩ := cd_mul w hd hl
  have Dl := ad_right w (an_group w) dc dl am_one_left cl
  have pD := be_mono w hE ib (aq_comm w iE (cd_axis w hE))
    (aq_comm w (bhc_assoc w ba al dl) (cd_axis w hE))
  have py' := within_trans w pD ⟨l,hl,Dl⟩
  have hu := (biv_seen w scan (fun _ _ _ _ _ => bnp_count w)).1
  have ly : Within Q e o l y := ⟨D,hD,an_swap w Dl⟩
  exact ⟨count_add w hu (count_mul w (rc_succ hd dc) hl cl) uy,
    within_trans w ly ⟨u,hu,an_swap w uy⟩,
    be_extent w (bds_harmonic_add w (bo_inside w) py' up uy) small⟩

#print axioms bws_upper_mass
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
