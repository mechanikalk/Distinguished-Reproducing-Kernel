import ThermalBlankSuccessor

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

/-- Exactly the open unit interval can occur. A single comparison
    row suffices to realize each of its quadrances. -/
theorem thermal_single_domain (w : rw_marked Q e o f M D P)
    (ee : Q e e) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (q : X) :
    ((∃ E', SingleBlank Q e o L E' q) ↔ ro_positive Q e o q ∧ ro_less Q e o q e) ∧
    (ro_positive Q e o q → ro_less Q e o q e → ∃ x, SingleBlank Q e o L (SameRow Q x) q) := by
  have realize : ro_positive Q e o q → ro_less Q e o q e →
      ∃ x, SingleBlank Q e o L (SameRow Q x) q := by
    rintro pq ⟨a,pa,qa⟩
    obtain ⟨h,t,shell⟩ := thermal_blank_shell w pq.1 pa qa
    obtain ⟨ph,_,nt,_,hq,_⟩ := thermal_cell_read w shell
    have pt := ro_times w ph pq hq
    obtain ⟨m,pm,tm,_⟩ := thermal_divide w pt (ro_unit w)
    obtain ⟨x,ax,xx⟩ := pm.1
    have diag := norm_pair_axis w (p:=x) ⟨x,ax,xx⟩
    refine ⟨x,thermal_peak_single w ee kc lp shell ⟨am_refl,diag,?_⟩ pm
      (am_reverse w tm) (fun _ xy _ => am_rev xy)⟩
    intro y b xy yy
    exact thermal_le_same w (ap_unique w yy (ap_compat w diag xy xy am_refl))
  refine ⟨⟨?_,?_⟩,realize⟩
  · rintro ⟨E',one⟩
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,pq,qe⟩ := thermal_single_read w ee kc lp two one
    exact ⟨pq,qe⟩
  rintro ⟨pq,qe⟩
  obtain ⟨x,one⟩ := realize pq qe
  exact ⟨SameRow Q x,one⟩

/-- Read q cubed as a point of the compact chart. Its measured
    quadrance is exactly the new singleton, in both directions. -/
theorem thermal_single_equation (w : rw_marked Q e o f M D P)
    (ee : Q e e) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r)
    {E' : X → Prop} (one : SingleBlank Q e o L E' q) (t : X) :
    SingleBlank Q e o L (RetainedRows Q e o K L E') t ↔
      ∃ u p c, hs_cube Q e o q u ∧ am_mul Q e o u u p ∧ RadialCell Q e o c t p := by
  obtain ⟨_,_,_,_,u,p,c,z,_,_,_,_,_,_,_,_,_,_,qu,uu,ep,cz,cell,_,_,_,_,_,_,_,rule,_⟩ :=
    thermal_blank_successor w ee kc lp two one
  have pc := (thermal_cell_read w cell).1
  constructor
  · intro next
    have tz := (am_cancel w pc.2 ((rule t).mp next) cz).mpr am_refl
    obtain ⟨_,np,v,cv,zv⟩ := (thermal_cell_iff w).mp cell
    exact ⟨u,p,c,qu,uu,(thermal_cell_iff w).mpr
      ⟨ep,np,v,cv,(ag_rows w tz am_refl am_refl).mpr zv⟩⟩
  rintro ⟨v,b,d,qv,vv,other⟩
  have uv := cube_same w qu qv
  have zt := (thermal_cell_order w cell other).2.mp (am_congr w uu vv uv uv)
  exact (rule t).mpr (am_move w cz am_refl zt am_refl)

#print axioms thermal_single_domain
#print axioms thermal_single_equation
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
