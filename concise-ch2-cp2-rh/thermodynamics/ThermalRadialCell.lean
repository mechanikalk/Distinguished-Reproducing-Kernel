import ThermalRadialOrder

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

/-- A single measured diagonal with quadrance q and squared radius r.
    The two observations have the same point and origin. -/
def RadialCell (Q : X → X → Prop) (e o h q r : X) : Prop :=
  ∃ x t, hs_pair Q e o true e x e x h ∧ ap_value Q e o x x r ∧
    hs_read Q e o true e x e o q t

theorem thermal_cell_iff (w : rw_marked Q e o f M D P) :
    RadialCell Q e o h q r ↔
      IntrinsicSum Q e r h ∧ ro_real_square Q e o r ∧
      ∃ t, am_mul Q e o h t e ∧ IntrinsicSum Q q t e := by
  constructor
  · rintro ⟨x,t,hx,xx,read⟩
    have er := (shell_equations (m:=o) w xx).1.mp hx
    obtain ⟨_,qt,ht,_⟩ := (zonal_coordinate (sign:=true) w xx am_refl er).mp read
    exact ⟨er,ro_diag w xx,t,ht,qt⟩
  rintro ⟨er,nr,t,ht,qt⟩
  obtain ⟨x,hx⟩ := (shell_compact_range w).mpr ⟨r,er,nr⟩
  obtain ⟨p,xp,_⟩ := ap_total w x x
  have pr := (an_group w).cancel ((shell_equations (m:=o) w xp).1.mp hx) er am_refl
  have xx := ap_compat w xp am_refl am_refl pr
  obtain ⟨y,hq,_⟩ := am_total w (ad_axis w ht) q
  have ye := ag_distrib w qt hq ht (am_one_right w (ad_axis w ht))
  have yr := (an_group w).cancel (an_swap w ye) er am_refl
  exact ⟨x,t,hx,xx,(zonal_coordinate (sign:=true) w xx am_refl er).mpr
    ⟨(compact_positive w hx).2,qt,ht,am_move w hq am_refl am_refl yr⟩⟩

theorem thermal_cell_read (w : rw_marked Q e o f M D P)
    (cell : RadialCell Q e o h q r) :
    ro_positive Q e o h ∧ ro_real_square Q e o q ∧ ro_real_square Q e o r ∧
    IntrinsicSum Q e r h ∧ am_mul Q e o h q r ∧
    ∃ g, am_mul Q e o r q g ∧ IntrinsicSum Q q g r ∧ ro_real_square Q e o g := by
  obtain ⟨x,t,hx,xx,read⟩ := cell
  have er := (shell_equations (m:=o) w xx).1.mp hx
  obtain ⟨_,qt,ht,hq⟩ := (zonal_coordinate (sign:=true) w xx am_refl er).mp read
  have aq := az_diff_axis w (ad_axis w (am_reverse w ht)) am_unit (an_swap w qt)
  have ph := compact_positive w hx
  have nr := ro_diag w xx
  have nq := ro_quot w ph.1 nr ph.2 (aq_comm w hq aq)
  obtain ⟨g,rq,_⟩ := am_total w (am_star_axis w (ro_self w nr)) q
  exact ⟨ph,nq,nr,er,hq,g,rq,ad_right w (an_group w) er am_one_left rq hq,
    ro_product w nr nq rq⟩

theorem thermal_cell_exists (w : rw_marked Q e o f M D P)
    (form : ∃ x, hs_pair Q e o true e x e x h) : ∃ q r, RadialCell Q e o h q r := by
  obtain ⟨x,hx⟩ := form
  obtain ⟨r,xx,_⟩ := ap_total w x x
  obtain ⟨q,t,read⟩ := radial_exists (x:=x) (sign:=true) w
    (fun hit => (compact_positive w hit).2 am_refl)
  exact ⟨q,r,x,t,hx,xx,read⟩

theorem thermal_cell_same (w : rw_marked Q e o f M D P)
    (cell : RadialCell Q e o h q r) (next : RadialCell Q e o h a b) :
    SameRow Q q a ∧ SameRow Q r b := by
  obtain ⟨er,_,t,ht,qt⟩ := (thermal_cell_iff w).mp cell
  obtain ⟨eb,_,u,hu,au⟩ := (thermal_cell_iff w).mp next
  have tu := (am_cancel w (thermal_cell_read w cell).1.2 ht hu).mpr am_refl
  exact ⟨(an_group w).cancel ((ag_rows w tu am_refl am_refl).mp (an_swap w qt))
    (an_swap w au) am_refl,(an_group w).cancel er eb am_refl⟩

#print axioms RadialCell
#print axioms thermal_cell_iff
#print axioms thermal_cell_read
#print axioms thermal_cell_exists
#print axioms thermal_cell_same
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
