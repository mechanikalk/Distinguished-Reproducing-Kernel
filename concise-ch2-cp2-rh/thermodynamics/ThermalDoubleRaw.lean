import ThermalRawFour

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

/-- The raw upper loss at the product of a nonidentity shell
    with itself exceeds four copies of the original loss. -/
theorem thermal_double_raw (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (eu : IntrinsicSum Q e u o) (sg : am_mul Q e o s G u) (rw : am_mul Q e o r W u)
    (row : ShellRow Q e o K L x h t d c j) (outer : ShellRow Q e o K L y H T E C J)
    (eh : ro_less Q e o e h) (hh : am_mul Q e o h h H)
    (one : StepLoss Q e o d c G W A F) (next : StepLoss Q e o E C G W Y B)
    (aa : IntrinsicSum Q A A m) (mm : IntrinsicSum Q m m n) :
    ro_positive Q e o A ∧ ro_less Q e o n Y := by
  obtain ⟨_,_,_,_,_,only,_,_,a,p,g,b,z,i,w₀,_,ea,_,ep,sa,_,he,hb,ba,aa',zi,rg⟩ :=
    thermal_raw_shell w k' l' two three eu sg rw row
  obtain ⟨_,_,_,_,_,last,_,_,a',_,g',b',z',i',w₁,_,ea',_,_,sy,_,HE,HB,_,pp,Zi,rg'⟩ :=
    thermal_raw_shell w k' l' two three eu sg rw outer
  have eq := am_congr w (thermal_coefficients w k' l' row).2.1 hh am_refl am_refl
  have same := (an_group w).cancel ep ea' eq
  have sq := am_move w pp (am_rev same) (am_rev same) am_refl
  have sa' := am_move w sa am_refl (am_rev (only _ _ one).1) am_refl
  have sy' := am_move w sy am_refl (am_rev (last _ _ next).1) am_refl
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  have ps := ro_rise w pr.1 (ro_unit w) three
  obtain ⟨k,rk,_⟩ := am_total w (ad_axis w rg) s
  have aw := am_compose w rk sa' rg
  have yw := am_compose w rk sy' rg'
  obtain ⟨l,kl,_⟩ := am_total w (ad_axis w aw) m
  obtain ⟨v,kv,_⟩ := am_total w (ad_axis w aw) n
  have lt := thermal_raw_four w (compact_positive w row.1) eh hh ea he hb ba aa' zi
    HE HB sq Zi (ag_distrib w aa aw aw kl) (ag_distrib w mm kl kl kv)
  have ph := compact_positive w row.1
  have pa := (ro_pos_iff w).mpr ((thermal_translate w
    ((rc_add_zero w am_refl).mpr am_refl) ea).mpr eh)
  have pz := ro_rise w ph.1 (ro_rise w ph.1 (ro_unit w) he) hb
  have pk := ro_times w pr ps rk
  exact ⟨(thermal_sign_factor w pk aw).2 (ro_times w pz (ro_times w pa pa aa') zi),
    (ro_dilate w pk kv yw).mpr lt⟩

#print axioms thermal_double_raw
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
