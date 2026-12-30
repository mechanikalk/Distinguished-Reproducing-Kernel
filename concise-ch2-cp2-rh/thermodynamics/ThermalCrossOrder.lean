import ThermalCrossSign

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

/-- The relative scale, both orientations and the tie are read
    from two crossed cells. Neither input is presumed earlier. -/
theorem thermal_cross_order (w : rw_marked Q e o f M D P)
    (ee : Q e e) (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (px : ro_positive Q e o x) (py : ro_positive Q e o y)
    (xz : am_mul Q e o x z e) (yv : am_mul Q e o y v e)
    (kx : K x v k) (ky : K y z h) (lx : L x v l) (ly : L y z r) :
    (∃ a A u, am_mul Q e o x v a ∧ hs_cube Q e o a A ∧ ro_positive Q e o A ∧
      am_mul Q e o A h k ∧ am_mul Q e o A l u ∧ IntrinsicSum Q u r o) ∧
    (SameRow Q x y ↔ L x v o) ∧ (ro_less Q e o x y ↔ ro_less Q e o k h) ∧
    (ro_less Q e o x y ↔ ro_positive Q e o l) := by
  have rx := ad_axis w xz
  have ry := ad_axis w yv
  have pz := inverse_positive w px xz
  have pv := inverse_positive w py yv
  obtain ⟨a,xa,_⟩ := am_total w rx v
  obtain ⟨b,yb,_⟩ := am_total w ry z
  have xv := hs_pair_product w (ro_self w pv.1) xa
  have yz := hs_pair_product w (ro_self w pz.1) yb
  have pa := ro_times w px pv xa
  have pb := ro_times w py pz yb
  have ab := aq_quad w xz (am_reverse w yv) xa (aq_comm w yb (ad_axis w (am_reverse w xz))) am_one_left
  obtain ⟨A,ca,_⟩ := denominator_cube w (ad_axis w ab)
  have pos := cube_positive w ca pa
  have k₁ := (k' _ _ _).mp kx
  have k₂ := (k' _ _ _).mp ky
  have l₁ := (l' _ _ _).mp lx
  have l₂ := (l' _ _ _).mp ly
  obtain ⟨ah,u,al,ur⟩ := thermal_cross_scale w ab ca pos.2 xv yz k₁ k₂ l₁ l₂
  have v' := (thermal_contact_one w ee).mpr (hs_pair_product w (ro_self w pv.1) yv)
  have z' := (thermal_contact_one w ee).mpr (hs_pair_product w (ro_self w pz.1) xz)
  have cell := (thermal_contact_cell w ee k' l').2
  have tie := (ac_level w rx ry v').trans (cell x v).1.symm
  refine ⟨⟨a,A,u,xa,ca,pos,ah,al,ur⟩,tie,?_⟩
  rcases ro_total w (ro_self w px.1) (ro_self w py.1) with eq|xy|yx
  · have ke := (((cell x v).2 ((ac_level w rx ry v').mp eq)).2 k).mp kx
    have he := (((cell y z).2 ((ac_level w ry rx z').mp (am_rev eq))).2 h).mp ky
    have kh := (compact_entries w k').2.1 e e k h ke he
    have lo := (partner_entries w l').2.1 x v l o lx (tie.mp eq)
    exact ⟨⟨fun lt => (ro_strict w lt eq).elim,fun lt => (ro_strict w lt kh).elim⟩,
      ⟨fun lt => (ro_strict w lt eq).elim,fun pl => (pl.2 lo).elim⟩⟩
  · have ae := (ro_dilate w pv (aq_comm w xa (ad_axis w (am_reverse w yv))) (am_reverse w yv)).mp xy
    have kh := thermal_cross_smaller w pa pb yz k₂ ca ah ae
    have pl := thermal_cross_positive w xv l₁ ae
    exact ⟨⟨fun _ => kh,fun _ => xy⟩,⟨fun _ => pl,fun _ => xy⟩⟩
  have be := (ro_dilate w pz (aq_comm w yb (ad_axis w (am_reverse w xz))) (am_reverse w xz)).mp yx
  have ba := am_reverse w ab
  obtain ⟨B,cb,_⟩ := denominator_cube w (ad_axis w ba)
  have bk := (thermal_cross_scale w ba cb (cube_positive w cb pb).2 yz xv k₂ k₁ l₂ l₁).1
  have hk := thermal_cross_smaller w pb pa xv k₁ cb bk be
  have pr := thermal_cross_positive w yz l₂ be
  have no : ¬ ro_less Q e o x y := fun xy => ro_strict w (ro_trans w xy yx) am_refl
  exact ⟨⟨fun xy => (no xy).elim,fun kh => (ro_strict w (ro_trans w kh hk) am_refl).elim⟩,
    ⟨fun xy => (no xy).elim,fun pl => ((ro_rise w (ro_times w pos pl al).1 pr ur).2 am_refl).elim⟩⟩

#print axioms thermal_cross_order
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
