import ThermalOutputFrame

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

/-- The two sets of measured cells before taking any contact
    readings on the inputs themselves. -/
def PairedOutputs (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (U' : X → Prop) (z : X) : Prop :=
  (∃ x y, U' x ∧ U' y ∧ K x y z) ∨
  ∃ u v, MatchedRows Q e o K L U' u ∧ MatchedRows Q e o K L U' v ∧ L u v z

/-- On any collection containing the unit, all contact readings
    together add precisely the unit's partner label. -/
theorem thermal_output_contact (w : rw_marked Q e o f M D P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {U' : X → Prop} (ue : U' e) (z : X) :
    CellOutputs Q e o K L U' z ↔ PairedOutputs Q e o K L U' z ∨ SameRow Q o z := by
  constructor
  · rintro (h|h|⟨x,y,_,_,xy,hit⟩)
    · exact .inl (.inl h)
    · exact .inl (.inr h)
    exact .inr (am_rev (((ac_partner_zero w ((lp x y z).mp hit)).1 ee).mpr xy))
  rintro ((h|h)|oz)
  · exact .inl h
  · exact .inr (.inl h)
  have pole := ((thermal_contact_cell w ee kc lp).2 e e).1.mpr ee
  exact .inr (.inr ⟨e,e,ue,ue,ee,
    (lp _ _ _).mpr ((ac_move w am_refl am_refl oz).2 ((lp _ _ _).mp pole))⟩)

theorem thermal_empty_matched (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {U' W' : X → Prop} (cover : ∀ z, W' z → U' z ∨ SameRow Q o z)
    (mz : MatchedRows Q e o K L W' z) :
    MatchedRows Q e o K L U' z ∨ SameRow Q o z := by
  obtain ⟨ball,x,i,wx,xi,zi⟩ := mz
  rcases cover x wx with ux|ox
  · exact .inl ⟨ball,x,i,ux,xi,zi⟩
  have xe := (shell_unit (x:=x) w kc lp).1.mpr (am_rev ox)
  have ie := (compact_entries w kc).2.1 x x i e xi xe
  exact .inr (am_rev ((shell_unit (x:=z) w kc lp).2.mp
    ((lp _ _ _).mpr ((ac_move w am_refl am_refl ie).2 ((lp _ _ _).mp zi)))))

/-- A cell with a blank input prints the unit on either face. -/
theorem thermal_empty_print (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (empty : SameRow Q o x ∨ SameRow Q o y)
    (cell : K x y z ∨ L x y z) : SameRow Q e z := by
  have pair : ap_value Q e o x y o := by
    rcases empty with ox|oy
    · exact ap_compat w (ap_zero w y) ox am_refl am_refl
    exact ap_null w ((am_is_zero w).mpr (am_rev oy)) x
  rcases cell with hit|hit
  · exact (compact_entries w kc).2.1 x y e z ((kc _ _ _).mpr (ac_unit w pair).1) hit
  exact (partner_entries w lp).2.1 x y e z ((lp _ _ _).mpr (ac_unit w pair).2) hit

/-- A blank input adds no new matched or compact output when the
    transverse unit reading is available. -/
theorem thermal_remove_empty (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {U' W' : X → Prop} (unit : ∀ z, SameRow Q e z → U' z)
    (cover : ∀ z, W' z → U' z ∨ SameRow Q o z) :
    ∀ z, PairedOutputs Q e o K L W' z → PairedOutputs Q e o K L U' z := by
  obtain ⟨_,u,v,_,_,_,_,mu,mv,_,_,_,_,_,uv⟩ := thermal_output_frame w kc lp
  have send : ∀ x, MatchedRows Q e o K L (SameRow Q e) x → MatchedRows Q e o K L U' x := by
    rintro x ⟨ball,y,a,ey,ya,xa⟩
    exact ⟨ball,y,a,unit y ey,ya,xa⟩
  have out : ∀ z, SameRow Q e z → PairedOutputs Q e o K L U' z :=
    fun z ez => .inr ⟨u,v,send _ mu,send _ mv,
      (lp _ _ _).mpr ((ac_move w am_refl am_refl ez).2 ((lp _ _ _).mp uv))⟩
  rintro z (⟨x,y,wx,wy,kz⟩|⟨x,y,mx,my,lz⟩)
  · rcases cover x wx with ux|ox
    · rcases cover y wy with uy|oy
      · exact .inl ⟨x,y,ux,uy,kz⟩
      exact out z (thermal_empty_print w kc lp (.inr oy) (.inl kz))
    exact out z (thermal_empty_print w kc lp (.inl ox) (.inl kz))
  rcases thermal_empty_matched w kc lp cover mx with ux|ox
  · rcases thermal_empty_matched w kc lp cover my with uy|oy
    · exact .inr ⟨x,y,ux,uy,lz⟩
    exact out z (thermal_empty_print w kc lp (.inr oy) (.inr lz))
  exact out z (thermal_empty_print w kc lp (.inl ox) (.inr lz))

#print axioms PairedOutputs
#print axioms thermal_output_contact
#print axioms thermal_empty_matched
#print axioms thermal_empty_print
#print axioms thermal_remove_empty
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
