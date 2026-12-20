import ThermalBand

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- A bound from one direct reading can be split across any
    prescribed product by absorbing its slack into the second cell. -/
theorem thermal_cell_cut (w : rw_marked Q e o f M D P)
    (cell : RadialCell Q e o H q r) (low : RadialLe Q e o l q) (high : RadialLe Q e o r u)
    (hx : ∃ x, hs_pair Q e o true e x e x h) (ky : ∃ y, hs_pair Q e o true e y e y k)
    (hk : am_mul Q e o h k H) :
    ∃ a b c d, RadialBand Q e o h a b ∧ RadialBand Q e o k c d ∧
      IntrinsicSum Q a c l ∧ IntrinsicSum Q b d u := by
  obtain ⟨a,b,first⟩ := thermal_cell_exists w hx
  obtain ⟨s,t,next⟩ := thermal_cell_exists w ky
  obtain ⟨Q',R,i,j,L,U,prod,_,_,als,but,qi,uj,ni,nj⟩ := thermal_cell_product w first next hk
  obtain ⟨qq,rr⟩ := thermal_cell_same w cell prod
  obtain ⟨c,ac⟩ := (an_group w).reversible.onto a l
  obtain ⟨d,bd⟩ := (an_group w).reversible.onto b u
  have ll := thermal_le_trans w low (thermal_le_trans w (thermal_le_same w qq) ⟨i,ni,qi⟩)
  have uu := thermal_le_trans w (thermal_le_trans w ⟨j,nj,uj⟩ (thermal_le_same w (am_rev rr))) high
  exact ⟨a,b,c,d,thermal_band_point w first,thermal_band_base next
    (thermal_le_cancel w ac als ll) (thermal_le_cancel w but bd uu),ac,bd⟩

/-- Divide two measured diagonals in order. Include equality,
    where the quotient is the origin's form diagonal. -/
theorem thermal_form_quotient (w : rw_marked Q e o f M D P)
    (px : ro_positive Q e o x) (ph : ro_positive Q e o h)
    (order : SameRow Q x h ∨ ro_less Q e o x h) :
    ∃ z, (∃ a, hs_pair Q e o true e a e a z) ∧ am_mul Q e o x z h := by
  rcases order with same | lt
  · exact ⟨e,(shell_compact_range w).mpr ⟨o,(rc_add_zero w am_refl).mpr am_refl,ro_zero⟩,
      am_move w (am_one_right w (am_star_axis w (ro_self w px.1))) am_refl am_refl same⟩
  obtain ⟨z,_,xz,_⟩ := thermal_divide w px ph
  obtain ⟨d,pd,ed⟩ := (ro_dilate w px (am_one_right w (ad_axis w xz)) xz).mpr lt
  exact ⟨z,(shell_compact_range w).mpr ⟨d,ed,pd.1⟩,xz⟩

/-- In xy=hk either x divides h in measured shells or y divides k.
    Only the order of the two form diagonals is used. -/
theorem thermal_cut_position (w : rw_marked Q e o f M D P)
    (px : ro_positive Q e o x) (ph : ro_positive Q e o h) (py : ro_positive Q e o y)
    (xy : am_mul Q e o x y H) (hk : am_mul Q e o h k H) :
    (∃ z, (∃ a, hs_pair Q e o true e a e a z) ∧ am_mul Q e o x z h ∧ am_mul Q e o z k y) ∨
    (∃ z, (∃ a, hs_pair Q e o true e a e a z) ∧ am_mul Q e o z h x ∧ am_mul Q e o y z k) := by
  have cut : ∀ {x y h k}, ro_positive Q e o x → ro_positive Q e o h →
      am_mul Q e o x y H → am_mul Q e o h k H → SameRow Q x h ∨ ro_less Q e o x h →
      ∃ z, (∃ a, hs_pair Q e o true e a e a z) ∧ am_mul Q e o x z h ∧ am_mul Q e o z k y := by
    intro X' Y' H' K' pX pH prod prod' order
    obtain ⟨z,form,xz⟩ := thermal_form_quotient w pX pH order
    obtain ⟨a,ha⟩ := form
    obtain ⟨b,zk,_⟩ := am_total w (am_star_axis w (ro_self w (compact_positive w ha).1)) K'
    have by' := (am_cancel w pX.2 (thermal_reassociate w xz zk prod') prod).mpr am_refl
    exact ⟨z,⟨a,ha⟩,xz,am_move w zk am_refl am_refl by'⟩
  rcases ro_total w (ro_self w px.1) (ro_self w ph.1) with same | lt | gt
  · exact .inl (cut px ph xy hk (.inl same))
  · exact .inl (cut px ph xy hk (.inr lt))
  obtain ⟨z,form,hz,zy⟩ := cut ph px hk xy (.inr gt)
  exact .inr ⟨z,form,aq_comm w hz (ad_axis w zy),aq_comm w zy (am_star_axis w (ro_self w py.1))⟩

#print axioms thermal_cell_cut
#print axioms thermal_form_quotient
#print axioms thermal_cut_position
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
