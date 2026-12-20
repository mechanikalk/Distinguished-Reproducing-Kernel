import ThermalPairedReturn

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

/-- A partner input determines a compact quadrance. Increasing
    its compact radius strictly increases the matched radius, and
    the entire larger sphere consists of partner inputs. -/
theorem thermal_partner_larger (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {U' V' : X → Prop}
    (cof : ∀ x r, U' x → ap_value Q e o x x r →
      ∃ y s, V' y ∧ ap_value Q e o y y s ∧ ro_less Q e o r s)
    (mu : MatchedRows Q e o K L U' u) :
    ∃ m b n, ap_value Q e o u u m ∧ ap_value Q e o b b n ∧ ro_less Q e o m n ∧
      ∀ v, ap_value Q e o v v n → MatchedRows Q e o K L V' v := by
  obtain ⟨_,x,d,ux,xd,ud⟩ := mu
  obtain ⟨r,h,_,m,t,_,_,a,xx,er,_,_,_,read,_,_,_,_,_,_,_,_,aa,_,ad,_⟩ :=
    thermal_reading w kc lp xd
  have uu := hs_single_diagonal w (.inr lp) ⟨d,ad,ud⟩ aa
  have old : RadialCell Q e o h m r :=
    ⟨x,t,(shell_equations (m:=o) w xx).1.mpr er,xx,read⟩
  obtain ⟨y,s,vy,yy,rs⟩ := cof x r ux xx
  obtain ⟨b,n,j,bb,nj,_,js,sphere⟩ := thermal_pair_sphere w kc lp vy yy
  obtain ⟨k,es⟩ := (an_group w).reversible.toProbeSum.total e s
  obtain ⟨_,kj,_⟩ := am_total w (an_sum_axis w am_unit yy.1 es) j
  have ke := am_move w kj am_refl am_refl ((an_group w).single
    (ad_right w (an_group w) es am_one_left (aq_comm w js yy.1) kj) (an_swap w nj))
  have larger : RadialCell Q e o k n s :=
    (thermal_cell_iff w).mpr ⟨es,ro_diag w yy,j,ke,nj⟩
  exact ⟨m,b,n,uu,bb,thermal_cell_increase w old larger rs,sphere⟩

/-- A single matched sphere lies strictly outside both old inputs.
    Its radius can be taken from either of the two larger spheres. -/
theorem thermal_partner_cover (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {U' V' : X → Prop}
    (cof : ∀ x r, U' x → ap_value Q e o x x r →
      ∃ y s, V' y ∧ ap_value Q e o y y s ∧ ro_less Q e o r s)
    (mu : MatchedRows Q e o K L U' u) (mv : MatchedRows Q e o K L U' v) :
    ∃ m n a h, ap_value Q e o u u m ∧ ap_value Q e o v v n ∧ ap_value Q e o a a h ∧
      ro_less Q e o m h ∧ ro_less Q e o n h ∧
      ∀ b, ap_value Q e o b b h → MatchedRows Q e o K L V' b := by
  obtain ⟨m,a,h,uu,aa,mh,first⟩ := thermal_partner_larger w kc lp cof mu
  obtain ⟨n,b,k,vv,bb,nk,last⟩ := thermal_partner_larger w kc lp cof mv
  rcases ro_total w (ro_self w (ro_diag w uu)) (ro_self w (ro_diag w vv)) with eq|mn|nm
  · exact ⟨m,n,a,h,uu,vv,aa,mh,ro_lt_rows w mh eq am_refl,first⟩
  · exact ⟨m,n,b,k,uu,vv,bb,ro_trans w mn nk,nk,last⟩
  exact ⟨m,n,a,h,uu,vv,aa,mh,ro_trans w nm mh,first⟩

#print axioms thermal_partner_larger
#print axioms thermal_partner_cover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
