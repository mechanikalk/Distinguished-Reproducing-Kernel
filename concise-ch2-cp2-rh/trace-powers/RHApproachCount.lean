import RHApproachAxis

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}
variable {A B C E F G H I J N R T U V W Y Z : X}

open Concise.ClaudeModel Concise.ClaudeModel.Fld
open Concise.FieldModel
open Concise.FieldModel.Euclid (Complex Line)
open Concise.FieldModel.Ordered (series)

variable {g' : Pt Complex} {M' D' P' N' : Pt Complex → Pt Complex → Prop}
variable {x' y' z' : Pt Complex}

local notation "R₀" => ContactLevel (Concise.ClaudeModel.Q (F := Complex))
local notation "E₀" => (pe : Pt Complex)
local notation "O₀" => (po : Pt Complex)

/-- Diagonal measurements on the unit axis read the field norm. -/
theorem approach_norm (w : rw_marked Concise.ClaudeModel.Q E₀ O₀ g' M' D' P')
    (v : rw_marked R₀ E₀ O₀ g' N' D' P')
    (ax : Aligned R₀ E₀ x') (xy : ap_value R₀ E₀ O₀ x' x' y') :
    y'.1 = Cplx.ofReal (Cplx.norm x'.1) := by
  have diag := approach_diagonal w v xy
  have eq := approach_axis w v ax
  rw [eq] at diag
  change y'.1 = x'.1 * x'.1† + (𝟘 : Complex) * (𝟘 : Complex)† at diag
  rw [Fld.zero_mul,Fld.add0] at diag
  exact diag.trans (Cplx.norm_eq x'.1)

/-- Every square on the constructed axis has an internal count above it. -/
theorem approach_majorize (w : rw_marked Concise.ClaudeModel.Q E₀ O₀ g' M' D' P')
    (v : rw_marked R₀ E₀ O₀ g' N' D' P')
    (px : ro_real_square R₀ E₀ O₀ x') :
    ∃ j y, rc_count R₀ E₀ O₀ j ∧ ro_real_square R₀ E₀ O₀ y ∧ IntrinsicSum R₀ x' y j := by
  have prod := (bare_transfer w (bare_level w).2).2.2.2
  have along (a : Complex) : Aligned R₀ E₀ (a,𝟘) :=
    ad_axis v ((prod _ pe _).mp (am_one_right w (rw_align (model_axis a))))
  have real := am_star_axis v (ro_self v px)
  obtain ⟨u,star,sq⟩ := px
  have xu := approach_norm w v (ad_axis v sq)
    (norm_pair_axis v (show NormAt R₀ E₀ O₀ u x' from ⟨u,star,sq⟩))
  let counts (t : Line) := rc_count R₀ E₀ O₀ (Cplx.ofReal t,𝟘)
  have step : ∀ t, counts t → counts (t + 𝟙) := by
    intro t ct
    refine rc_succ ct (approach_sum w v (along _) am_unit (along _) ?_)
    exact Cplx.ext rfl (Fld.add0 𝟘)
  obtain ⟨b,t,cb,tb⟩ := approach_bound (Cplx.norm u.1) counts (rc_null am_refl) step
  let a : Pt Complex := (Cplx.ofReal t,𝟘)
  obtain ⟨y,ay,_⟩ := ap_total v a a
  have yt := approach_norm w v (along _) ay
  have tt : Cplx.norm a.1 = t*t := by
    change t*t + (𝟘 : Line)*𝟘 = t*t
    rw [Fld.zero_mul,Fld.add0]
  refine ⟨(Cplx.ofReal b,𝟘),y,cb,ro_diag v ay,approach_sum w v real ay.1 (along _) ?_⟩
  rw [xu,yt,tt]
  exact Cplx.ext tb (Fld.add0 𝟘)

/-- The inverse of a positive tolerance is a square. Multiplying its
    count bound by the tolerance gives the exact threshold 1 ≤ j a. -/
theorem approach_cofinal (w : rw_marked Concise.ClaudeModel.Q E₀ O₀ g' M' D' P')
    (v : rw_marked R₀ E₀ O₀ g' N' D' P')
    (pa : ro_positive R₀ E₀ O₀ x') :
    ∃ j b y, rc_count R₀ E₀ O₀ j ∧ am_mul R₀ E₀ O₀ j x' b ∧
      ro_real_square R₀ E₀ O₀ y ∧ IntrinsicSum R₀ E₀ y b := by
  have ax := am_star_axis v (ro_self v pa.1)
  obtain ⟨u,_,_,_,au,ua,_⟩ := am_inverse v ax pa.2
  have pu := ro_quot v pa.1 (ro_unit v).1 pa.2 ua
  obtain ⟨j,c,cj,pc,uc⟩ := approach_majorize w v pu
  obtain ⟨y,ac,_⟩ := am_total v ax c
  obtain ⟨b,aj,_⟩ := am_total v ax j
  exact ⟨j,b,y,cj,aq_comm v aj (am_star_axis v (rc_self v cj)),ro_product v pa.1 pc ac,
    ag_distrib v uc au ac aj⟩

#print axioms approach_norm
#print axioms approach_majorize
#print axioms approach_cofinal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
