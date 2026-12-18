import RHCalibrationMove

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

variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool} {A B C E F G U V W Z : X × X}
variable {R S : (X × X) → (X × X) → Prop} {T : X → X → Prop}


/-- Read a cell by comparing it with (a,e), changing one slot at
    a time. The witnesses are intermediate names, never a supplied
    scalar operation, conjugation, basis complement or pairing. -/
def CalValue (A : X → X → Prop) (E : X → X → X → Prop) (e o x y a : X) :=
  A e a ∧ ∃ q t p,
    CalMove E o e a q ∧ CalMove E o q e t ∧ CalMove E o t q p ∧
    CalMove E o p t y ∧ CalMove E o y p x

theorem calibration_path (w : rw_marked Q e o f M D P)
    (h : ap_value Q e o x y a) :
    ∃ q t p, ap_value Q e o q e a ∧ ap_value Q e o q t a ∧
      ap_value Q e o p t a ∧ ap_value Q e o p y a := by
  have ref := ap_scalar w h.1
  obtain ⟨b,fy,_⟩ := ap_total w f y
  rcases ag_classify w b with zb|⟨k,bk⟩
  · obtain ⟨c,ey,_⟩ := ap_total w e y
    rcases ag_classify w c with zc|⟨j,cj⟩
    · have zero := calibration_zero w ey fy zc zb
      have za := ap_unique w (ap_null w zero x) h
      have ae := ap_compat w (ap_zero w e) am_refl am_refl za
      exact ⟨o,e,o,ae,ae,ae,ap_compat w (ap_zero w y) am_refl am_refl za⟩
    obtain ⟨u,au,_⟩ := am_total w h.1 f
    obtain ⟨q,aq⟩ := (an_group w).reversible.toProbeSum.total a u
    obtain ⟨qe,qf⟩ := ap_coordinates w aq au h.1
    have nz := fun (z : SameRow Q c o) => (am_is_zero w).mpr z j cj
    obtain ⟨t,v,p,tv,uv,py⟩ := calibration_adjust w h.1 ey nz u
    have rv := am_closed w tv am_unit
    exact ⟨q,f,p,qe,qf,(ap_coordinates w (frame_swap uv) au rv).2,py⟩
  have nz := fun (z : SameRow Q b o) => (am_is_zero w).mpr z k bk
  obtain ⟨t,_,p,tv,uv,py⟩ := calibration_adjust w h.1 fy nz a
  exact ⟨a,e,p,ref,ref,(ap_coordinates w uv tv h.1).1,py⟩

theorem calibration_value (w : rw_marked Q e o f M D P) :
    CalValue (Contact.A Q) (Contact.Agree Q) e o x y a ↔ ap_value Q e o x y a := by
  constructor
  · rintro ⟨axis,q,t,p,aq,et,qp,ty,px⟩
    have qe := (calibration_left w (ap_scalar w (frame_direction.mp axis))).mp aq
    have qt := (calibration_right w qe).mp et
    have pt := (calibration_left w qt).mp qp
    have py := (calibration_right w pt).mp ty
    exact (calibration_left w py).mp px
  intro h
  obtain ⟨q,t,p,qe,qt,pt,py⟩ := calibration_path w h
  exact ⟨frame_direction.mpr h.1,q,t,p,(calibration_left w (ap_scalar w h.1)).mpr qe,
    (calibration_right w qe).mpr qt,(calibration_left w qt).mpr pt,
    (calibration_right w pt).mpr py,(calibration_left w py).mpr h⟩

#print axioms CalValue
#print axioms calibration_path
#print axioms calibration_value
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
