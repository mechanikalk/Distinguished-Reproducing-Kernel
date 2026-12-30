import BYgLimit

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

/-- For every required radius one finite prime exclusion works before
    a layer or its presentation is specified. -/
theorem byg_supply (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o) (hb : rc_count Q e o b) :
    BVOutside Q e o (fun p => ∃ m r c, Within Q e o b r ∧
      ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G → BYgGrid Q e o A B h i G p m r c) := by
  obtain ⟨a,ha,aa⟩ := bce_box w hA
  obtain ⟨d,hd,bd⟩ := bce_box w hB
  obtain ⟨l,hl,al,dl⟩ := bzk_gather w ha hd
  obtain ⟨q,hq,lq,bq⟩ := bzk_gather w hl hb
  have hh := ((bu_mask w hA hB).2 h mask).1
  refine bv_map (bv_join w (bv_keep hh nh) (bce_wide w hq)) ?_
  rintro p hp ⟨ph,wide⟩
  have fit : BHwFits Q e o A B p q :=
    ⟨be_extent w (within_trans w al lq) aa,be_extent w (within_trans w dl lq) bd,wide⟩
  obtain ⟨r,top⟩ := (bhw_max w hA hB hp.1).resolve_right (fun no => no q hq fit)
  obtain ⟨m,hm,pp⟩ := cd_mul w hp.1 hp.1
  obtain ⟨c,s,read,_⟩ := bye_scan w kc lc hA hB hp hm
  refine ⟨m,r,c,within_trans w bq (top.2.2 q hq fit),?_⟩
  intro i G path
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  obtain ⟨v,gv⟩ := data.1 p hp.1 hp.2.1
  obtain ⟨t,pi⟩ := (an_group w).reversible.toProbeSum.total p i
  have jump := (bgd_jump w data hp gv).mpr am_refl
  exact ⟨hp,ph,pp,top,(count_read_counts w read).2.1,v,t,jump,pi,
    (bye_end w kc lc hA hB mask hp ph pp read path pi v).mp jump⟩

#print axioms byg_supply
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
