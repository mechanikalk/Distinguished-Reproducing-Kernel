import ThermalCellOutputs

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

/-- The first partner diagonal matching the compact unit has
    positive radius. Its perpendicular at the same radius also
    matches. Their mixed cell prints the unit again. -/
theorem thermal_output_frame (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    let U' := SameRow Q e
    ∃ d u v m, K e e d ∧ L u u d ∧ L v v d ∧
      MatchedRows Q e o K L U' u ∧ MatchedRows Q e o K L U' v ∧
      ro_positive Q e o m ∧ ap_value Q e o u u m ∧ ap_value Q e o v v m ∧
      ap_value Q e o u v o ∧ ¬ SameRow Q u v ∧ L u v e := by
  intro U'
  obtain ⟨d,ed,_⟩ := (compact_entries w kc).2.2 e
  obtain ⟨u,mu,ud⟩ := thermal_matched_row w kc lp (U':=U') (x:=e) am_refl ed
  obtain ⟨m,uu,_⟩ := ap_total w u u
  have nm : ¬ SameRow Q m o := by
    intro zero
    have ue := (shell_unit (x:=u) w kc lp).2.mpr ((ah_anisotropic w uu).mp zero)
    have de := (partner_entries w lp).2.1 u u d e ud ue
    have hit := (kc e e e).mpr ((ac_move w am_refl am_refl de).1 ((kc _ _ _).mp ed))
    exact am_one_live w ((shell_unit (x:=e) w kc lp).1.mp hit)
  obtain ⟨v,⟨_,_,vv,uv⟩,_⟩ := frame_complete w uu nm
  obtain ⟨h,t,sh,ht,td⟩ := (hs_partner w).mp ((lp u u d).mp ud)
  have neg := (shell_equations (p:=e) w vv).2.mpr ((shell_equations (p:=e) w uu).2.mp sh)
  have vd := (lp v v d).mpr ((hs_partner w).mpr ⟨h,t,neg,ht,td⟩)
  have ball := (hs_ball w neg).mpr ((hs_ball w sh).mp mu.1)
  refine ⟨d,u,v,m,ed,ud,vd,mu,⟨ball,e,d,am_refl,ed,vd⟩,⟨ro_diag w uu,nm⟩,uu,vv,uv,?_,
    (lp u v e).mpr (ac_unit w uv).2⟩
  exact fun eq => nm (ap_unique w (ap_compat w uu am_refl eq am_refl) uv)

/-- The unit repeats by an actual transverse reading and the
    unit contact emits all names of the blank. -/
theorem thermal_output_seed (w : rw_marked Q e o f M D P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    let U' := SameRow Q e
    (∀ z, SameRow Q e z → CellOutputs Q e o K L U' z) ∧
    (∀ z, SameRow Q o z → CellOutputs Q e o K L U' z) ∧
    ¬ ((∃ x y, U' x ∧ U' y ∧ K x y o) ∨
      ∃ u v, MatchedRows Q e o K L U' u ∧ MatchedRows Q e o K L U' v ∧ L u v o) := by
  intro U'
  obtain ⟨_,u,v,_,_,_,_,mu,mv,_,_,_,_,_,uv⟩ := thermal_output_frame w kc lp
  have test := (thermal_contact_cell w ee kc lp).2
  refine ⟨fun z ez => .inr (.inl ⟨u,v,mu,mv,
    (lp _ _ _).mpr ((ac_move w am_refl am_refl ez).2 ((lp _ _ _).mp uv))⟩),?_,?_⟩
  · intro z oz
    have pole := (test e e).1.mpr ee
    exact .inr (.inr ⟨e,e,am_refl,am_refl,ee,
      (lp _ _ _).mpr ((ac_move w am_refl am_refl oz).2 ((lp _ _ _).mp pole))⟩)
  rintro (⟨x,y,ex,ey,xy⟩|⟨x,y,mx,my,xy⟩)
  · have eo := (kc e e o).mpr ((ac_move w (am_rev ex) (am_rev ey) am_refl).1 ((kc _ _ _).mp xy))
    obtain ⟨d,ed,pd⟩ := (compact_entries w kc).2.2 e
    exact pd.2 ((compact_entries w kc).2.1 e e d o ed eo)
  exact ((test x y).2 ((test x y).1.mp xy)).1 ⟨mx.1,my.1⟩

#print axioms thermal_output_frame
#print axioms thermal_output_seed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
