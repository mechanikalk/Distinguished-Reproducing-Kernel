import RHActFaces
import RHAreaSelection

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B R S N T : X → X → Prop}
variable {U V : X → X → X → Prop}


/-- The scalar acting on the point is determined by ordinary area
    transport on any one pair of columns of nonzero area. -/
theorem act_ratio (w : rw_marked Q e o f M D P) (aa : Aligned Q e a)
    (ca : am_mul Q e o c a b) (cp : am_mul Q e o c p z) :
    ∃ t, am_mul Q e o a z t ∧ am_mul Q e o b p t := by
  obtain ⟨t,az,_⟩ := am_total w aa z
  exact ⟨t,az,am_compose w (aq_comm w ca aa) cp az⟩

theorem act_cancel (w : rw_marked Q e o f M D P) (aa : Aligned Q e a)
    (ca : am_mul Q e o c a b) (nz : ¬ Origin Q a)
    (same : ∃ t, am_mul Q e o a z t ∧ am_mul Q e o b p t) : am_mul Q e o c p z := by
  obtain ⟨v,cv,_⟩ := am_total w (ad_axis w ca) p
  obtain ⟨t,az,bt⟩ := same
  obtain ⟨r,av,br⟩ := act_ratio w aa ca cv
  have na := fun h => nz ((am_is_zero w).mpr h)
  have vz := (am_cancel w na av az).mpr (am_congr w br bt am_refl am_refl)
  exact am_move w cv am_refl am_refl vz

/-- No power or determinant occurs in the comparison between
    an arbitrary area before and after the same chart operation. -/
theorem act_area (w : rw_marked Q e o f M D P)
    (test : wa Q e f o u v a ∧
      ChartBack Q e o true x y u i ∧ ChartBack Q e o true x y v j ∧ wa Q e f o i j b) :
    (CellAction Q (CalFirst (Contact.Agree Q)) x y p z → ∃ t, am_mul Q e o a z t ∧ am_mul Q e o b p t) ∧
    (¬ Origin Q a → (∃ t, am_mul Q e o a z t ∧ am_mul Q e o b p t) → CellAction Q (CalFirst (Contact.Agree Q)) x y p z) := by
  obtain ⟨uv,ui,vj,ij⟩ := test
  obtain ⟨_,dir⟩ := hs_section_direction w v
  have aa := (dir uv).1
  obtain ⟨d,base⟩ := hs_total w true am_unit am_unit x y
  obtain ⟨c,cube,axis⟩ := denominator_cube w (hs_axis w base)
  obtain ⟨r,cr,_⟩ := am_total w axis a
  have ca := am_move w cr am_refl am_refl
    (wa_unique w (back_area w base uv ui vj cube cr) ij)
  obtain ⟨k,l⟩ := area_agreement w
  have s := rax_solution_iff.mpr (au_criterion.mpr ⟨o,f,M,D,P,w,k,l⟩)
  have ka : AreaCompact Q e o f x y c := (back_det w base).mpr cube
  have eq := (act_cell s (ra_origin w) x y p z).1.trans
    (act_apply w (compact_entries w k).2.1 ka)
  exact ⟨fun hit => act_ratio w aa ca (eq.mp hit),
    fun na h => eq.mpr (act_cancel w aa ca na h)⟩

#print axioms act_ratio
#print axioms act_cancel
#print axioms act_area
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
