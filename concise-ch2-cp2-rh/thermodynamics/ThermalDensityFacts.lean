import ThermalSubdivision
import ThermalBisection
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

/-- A finite weight per unit of quadrance. The endpoints are
    measured independently. There is no density or limiting value
    in the definition. -/
def ShellSecant (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (Y B h H a : X) : Prop :=
  ∃ x t d c j z T E C J q p v g,
    ShellRow Q e o K L x h t d c j ∧ ShellRow Q e o K L z H T E C J ∧
    hs_read Q e o true e x e o q t ∧ hs_read Q e o true e z e o p T ∧
    ro_less Q e o h H ∧ IntrinsicSum Q q v p ∧
    ShellWeight Q e o K L Y B h d j H g ∧ am_mul Q e o v a g

/-- A measured form diagonal can be used with its original
    representative in a shell row. -/
theorem thermal_density_row (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hx : hs_pair Q e o true e x e x h) :
    ∃ t d c j, ShellRow Q e o K L x h t d c j := by
  obtain ⟨d,kd,_⟩ := (compact_entries w k').2.2 x
  obtain ⟨_,t,c,j,⟨_,read,_,dt,resp⟩,_⟩ := thermal_probe w k' l' kd
  exact ⟨t,d,c,j,hx,read,kd,dt,resp⟩

/-- Three readings of hJ. Here d=h³, c=h² and q is the
    quadrance on this shell. In particular d+hJ=c². -/
theorem thermal_density_facts (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (row : ShellRow Q e o K L x h t d c j)
    (read : hs_read Q e o true e x e o q t)
    (hj : am_mul Q e o h j R) :
    ro_positive Q e o d ∧ ro_real_square Q e o j ∧ ro_real_square Q e o R ∧
    am_mul Q e o d q j ∧ am_mul Q e o t R j ∧
    (SameRow Q R o ↔ SameRow Q x o) ∧
    ∃ z, am_mul Q e o c c z ∧ am_mul Q e o h d z ∧
      IntrinsicSum Q d R z ∧ am_mul Q e o z q R := by
  obtain ⟨ht,hh,hc,cj⟩ := thermal_coefficients w k' l' row
  obtain ⟨a,xx,_⟩ := ap_total w x x
  have ea := (shell_equations (m:=o) w xx).1.mp row.1
  obtain ⟨_,qt,_,hq⟩ := (zonal_coordinate (sign:=true) w xx am_refl ea).mp read
  have ph := compact_positive w row.1
  have pc := ro_times w ph ph hh
  have pd := ro_times w ph pc hc
  have rh := ad_axis w ht
  have rc := am_closed w hh rh
  have rd := am_closed w hc rc
  obtain ⟨b,dq,_⟩ := am_total w rd q
  have bc := ag_distrib w qt dq row.2.2.2.1 (am_one_right w rd)
  have dj := am_move w dq am_refl am_refl ((an_group w).cancel (an_swap w bc) cj am_refl)
  obtain ⟨v,tr,_⟩ := am_total w (ad_axis w (am_reverse w ht)) R
  have tr' := am_move w tr am_refl am_refl
    (am_rev (am_assoc w (am_reverse w ht) hj am_one_left tr))
  have cell : RadialCell Q e o h q a := ⟨x,t,row.1,xx,read⟩
  have nq := (thermal_cell_read w cell).2.1
  have nq0 : SameRow Q q o ↔ SameRow Q x o := by
    exact ⟨fun qo => (ah_anisotropic w xx).mp ((am_zero w hq).mpr (.inr qo)),
      fun xo => ((am_zero w hq).mp ((ah_anisotropic w xx).mpr xo)).resolve_left ph.2⟩
  have j0 : SameRow Q j o ↔ SameRow Q x o :=
    (am_zero w dj).trans ⟨fun hit => nq0.mp (hit.resolve_left pd.2),fun xo => .inr (nq0.mpr xo)⟩
  have nj : ro_real_square Q e o j := by
    rcases ro_cases w q with qo|n
    · exact ro_transport w ro_zero (am_rev (j0.mpr (nq0.mp qo)))
    exact (ro_times w pd ⟨nq,n⟩ dj).1
  have nr : ro_real_square Q e o R := by
    rcases ro_cases w j with jo|n
    · exact ro_transport w ro_zero (am_rev ((am_zero w hj).mpr (.inr jo)))
    exact (ro_times w ph ⟨nj,n⟩ hj).1
  obtain ⟨z,hd,_⟩ := am_total w rh d
  obtain ⟨p,cc,_⟩ := am_total w rc c
  have cc' := am_move w cc am_refl am_refl (am_assoc w hh hc cc hd)
  obtain ⟨l,zq,_⟩ := am_total w (am_closed w hd rd) q
  exact ⟨pd,nj,nr,dj,tr',(am_zero w hj).trans
    ⟨fun hit => j0.mp (hit.resolve_left ph.2),fun xo => .inr (j0.mpr xo)⟩,
    z,cc',hd,ag_distrib w cj hc hj hd,am_move w zq am_refl am_refl (am_assoc w hd dj zq hj)⟩

#print axioms ShellSecant
#print axioms thermal_density_row
#print axioms thermal_density_facts
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
