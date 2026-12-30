import ThermalInsideRadii
import ThermalTurnLarge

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

/-- The greater of two attained squared radii is itself attained. -/
theorem thermal_inside_together (w : rw_marked Q e o f M D P)
    {U' : X → Prop} (ha : InsideRadii Q e o U' a) (hb : InsideRadii Q e o U' b) :
    ∃ x r, U' x ∧ ap_value Q e o x x r ∧ ro_less Q e o a r ∧ ro_less Q e o b r := by
  obtain ⟨x,r,ux,xx,ar⟩ := ha
  obtain ⟨y,s,uy,yy,bs⟩ := hb
  rcases ro_total w (ro_self w (ro_diag w xx)) (ro_self w (ro_diag w yy)) with eq|lt|gt
  · exact ⟨y,s,uy,yy,ro_lt_rows w ar am_refl eq,bs⟩
  · exact ⟨y,s,uy,yy,ro_trans w ar lt,bs⟩
  exact ⟨x,r,ux,xx,ar,ro_trans w bs gt⟩

/-- The diagonal (1+r)^3 exceeds r even before squaring. -/
theorem thermal_inside_diagonal (w : rw_marked Q e o f M D P)
    (nr : ro_real_square Q e o r) (er : IntrinsicSum Q e r h)
    (hh : am_mul Q e o h h c) (hc : am_mul Q e o h c d) :
    ro_less Q e o r d := by
  have ph := ro_rise w nr (ro_unit w) (an_swap w er)
  have eh : RadialLe Q e o e h := ⟨r,nr,er⟩
  have he := am_one_right w (ad_axis w hh)
  have ec := thermal_le_trans w eh (thermal_le_scale w ph.1 eh he hh)
  exact thermal_strict_weak w ⟨e,ro_unit w,an_swap w er⟩ (thermal_le_scale w ph.1 ec he hc)

theorem thermal_inside_product (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    {U' : X → Prop} (loop : PairPass Q e o K L U' U')
    (ha : InsideRadii Q e o U' a) (hb : InsideRadii Q e o U' b)
    (pa : ro_real_square Q e o a) (ab : am_mul Q e o a b z) :
    InsideRadii Q e o U' z := by
  obtain ⟨x,r,ux,xx,ar,br⟩ := thermal_inside_together w ha hb
  obtain ⟨d,xd,pd⟩ := (compact_entries w kc).2.2 x
  obtain ⟨_,sh,_,hh,hc⟩ := (hs_compact w).mp ((kc _ _ _).mp xd)
  have rd := thermal_inside_diagonal w (ro_diag w xx)
    ((shell_equations (m:=o) w xx).1.mp sh) hh hc
  obtain ⟨s,dd,_⟩ := am_total w (am_star_axis w (ro_self w pd.1)) d
  obtain ⟨g,pg,ag⟩ := ar
  have pr := ro_rise w pa pg ag
  obtain ⟨_,rr,_⟩ := am_total w xx.1 r
  have low := thermal_turn_le_mul w pa pr.1 (thermal_weak (show ro_less Q e o a r from ⟨g,pg,ag⟩))
    (thermal_weak br) ab rr
  exact thermal_inside_pass w kc loop
    ⟨d,s,.inl ⟨x,x,ux,ux,xd⟩,norm_pair_axis w ⟨d,ro_self w pd.1,dd⟩,
      thermal_le_lt w low (thermal_positive_product_lt w pr pr rd rd rr dd)⟩

#print axioms thermal_inside_together
#print axioms thermal_inside_diagonal
#print axioms thermal_inside_product
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
