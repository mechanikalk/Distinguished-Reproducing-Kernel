import RHApproachBound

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

variable {F : Type} [Fld F]

variable {g' : Pt F} {M' D' P' N' : Pt F → Pt F → Prop}
variable {x' y' z' : Pt F}

local notation "R₀" => ContactLevel (Concise.ClaudeModel.Q (F := F))
local notation "E₀" => (pe : Pt F)
local notation "O₀" => (po : Pt F)

/-- Transfer alignment back to the field plane without assuming
    injectivity of arbitrary presentations. -/
theorem approach_axis (w : rw_marked Concise.ClaudeModel.Q E₀ O₀ g' M' D' P')
    (v : rw_marked R₀ E₀ O₀ g' N' D' P')
    (ax : Aligned R₀ E₀ x') : x' = (x'.1,𝟘) := by
  have prod := (bare_transfer w (bare_level w).2).2.2.2
  have raw := ad_axis w ((prod x' pe x').mpr (am_one_right v ax))
  obtain ⟨b,hb⟩ := (model_axis_iff x').mp (hs_model_radial raw)
  rw [hb]

theorem approach_sum (w : rw_marked Concise.ClaudeModel.Q E₀ O₀ g' M' D' P')
    (v : rw_marked R₀ E₀ O₀ g' N' D' P')
    (ax : Aligned R₀ E₀ x') (ay : Aligned R₀ E₀ y') (az : Aligned R₀ E₀ z')
    (eq : x'.1 + y'.1 = z'.1) : IntrinsicSum R₀ x' y' z' := by
  obtain ⟨b,ab⟩ := (an_group v).reversible.toProbeSum.total x' y'
  have coord := (rival_model w).2 _ _ _ ab pe
  rw [h_pe,h_pe,h_pe] at coord
  have same : b = z' :=
    (approach_axis w v (an_sum_axis v ax ay ab)).trans
      ((congrArg (fun d : F => (d,(𝟘 : F))) (coord.trans eq)).trans (approach_axis w v az).symm)
  exact same ▸ ab

theorem approach_diagonal (w : rw_marked Concise.ClaudeModel.Q E₀ O₀ g' M' D' P')
    (v : rw_marked R₀ E₀ O₀ g' N' D' P')
    (xy : ap_value R₀ E₀ O₀ x' x' y') : y'.1 = Concise.ClaudeModel.h x' x' := by
  have cp := (bare_product v (bare_level w).1 xy).mpr (am_one_right v xy.1)
  have eq := (rival_model w).1 _ _ _ _ cp pe
  rw [h_pe,h_pe] at eq
  exact eq.trans (mul1 _)

#print axioms approach_axis
#print axioms approach_sum
#print axioms approach_diagonal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
