import ThermalBlankClass
import ThermalContactFloor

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

/-- A single blank is enough. Reading only the compact diagonal
    of its witness supplies two contacts on this shell and a contact
    on a strictly smaller shell. The collections need no peak. -/
theorem thermal_blank_advance (w : rw_marked Q e o f M D P) (ee : Q e e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e s) {U' V' : X → Prop}
    (next : ∀ y d, U' y → K y y d → V' d) (hit : BlankOn Q e o L U' q z) :
    SplitBlank Q e o L V' q ∧ ∃ a u, BlankOn Q e o L V' a u ∧ ro_less Q e o a q := by
  obtain ⟨⟨v,read⟩,y,uy,blank⟩ := hit
  obtain ⟨i,yy,_⟩ := ap_total w y y
  obtain ⟨t,zz,_⟩ := ap_total w z z
  obtain ⟨b,et⟩ := (an_group w).reversible.toProbeSum.total e t
  have old : RadialCell Q e o b q t :=
    ⟨z,v,(shell_equations (m:=o) w zz).1.mpr et,zz,read⟩
  obtain ⟨d,kd,pd⟩ := (compact_entries w k').2.2 y
  have vd := next y d uy kd
  obtain ⟨_,hy,_,hh,hc⟩ := (hs_compact w).mp ((k' _ _ _).mp kd)
  obtain ⟨m,_,dd,im,_⟩ := thermal_radius_step w yy
    ((shell_equations (m:=o) w yy).1.mp hy) hh hc
  obtain ⟨_,mul,_⟩ := am_total w (am_star_axis w (ro_self w pd.1)) d
  have eq := ap_unique w (norm_pair_axis w (p:=d) ⟨d,ro_self w pd.1,mul⟩) dd
  have dm := am_move w mul am_refl am_refl eq
  have pm := ro_times w pd pd dm
  obtain ⟨u,pu,du,_⟩ := thermal_divide w pd (ro_unit w)
  have au := ro_self w pu.1
  obtain ⟨p,uu,_⟩ := am_total w (am_star_axis w au) u
  have mp := aq_quad w du du dm uu am_one_left
  have test := (thermal_contact_cell w ee k' l').2
  have yz := (test y z).1.mp blank
  obtain ⟨le,tie⟩ := thermal_contact_floor w ee yy zz yz (thermal_weak im) pm mp
  have pt : ro_less Q e o p t := by
    rcases ro_total w (ro_self w (inverse_positive w pm mp).1) (ro_self w (ro_diag w zz))
      with same|lt|gt
    · exact False.elim (ro_strict w im (tie (am_rev same)))
    · exact lt
    exact False.elim (ro_strict w (thermal_le_lt w le gt) am_refl)
  obtain ⟨x,j,dx,dj,xx,jj,ne⟩ := thermal_contact_split w ee two du au uu pt
  refine ⟨⟨x,j,⟨thermal_blank_read w old xx,d,vd,(test d x).1.mpr dx⟩,
    ⟨thermal_blank_read w old jj,d,vd,(test d j).1.mpr dj⟩,ne⟩,?_⟩
  have up := norm_pair_axis w (p:=u) ⟨u,au,uu⟩
  obtain ⟨g,ep⟩ := (an_group w).reversible.toProbeSum.total e p
  obtain ⟨a,l,small⟩ := radial_exists (x:=u) (sign:=true) w
    (fun hx => (compact_positive w hx).2 am_refl)
  have first : RadialCell Q e o g a p :=
    ⟨u,l,(shell_equations (m:=o) w up).1.mpr ep,up,small⟩
  have contact := (thermal_contact_tie w ee pd du uu).1
  exact ⟨a,u,⟨⟨l,small⟩,d,vd,(test d u).1.mpr contact⟩,(thermal_cell_order w first old).1.mp pt⟩

#print axioms thermal_blank_advance
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
