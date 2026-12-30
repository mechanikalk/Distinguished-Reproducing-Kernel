import ThermalRetainedContact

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

/-- Arbitrary scalar precision for contacts of the growing collection
    is equivalent to cofinality of the counts. The test allows any
    contact, at any positive stage, without prescribing the minimum. -/
theorem thermal_contact_cofinal (w : rw_marked Q e o f M D P) (ee : Q e e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    (∀ g, ro_positive Q e o g →
      ∃ n V' y z t v, ¬ SameRow Q n o ∧
        RetentionAfter Q e o K L (SameRow Q o) n V' ∧
        V' y ∧ Q y z ∧ ap_value Q e o z z t ∧
        am_mul Q e o g t v ∧ ro_less Q e o v e) ↔
    ∀ g, ro_positive Q e o g → ∃ n, rc_count Q e o n ∧ ro_less Q e o g n := by
  constructor
  · intro close g pg
    obtain ⟨n,V',y,z,t,v,nz,run,vy,yz,zz,gt,ve⟩ := close g pg
    obtain ⟨_,_,m,_,p,cm,_,_,_,_,_,_,_,_,_,_,mp,pp,_,_,least,_⟩ :=
      thermal_retained_contact w ee k' l' nz run
    obtain ⟨u,gu,_⟩ := am_total w (ad_axis w gt) p
    have uv := thermal_le_scale w pg.1 (least.2.2 _ _ _ vy yz zz) gu gt
    exact ⟨m,cm,(ro_dilate w pp (aq_comm w gu (ad_axis w (am_reverse w mp)))
      (am_reverse w mp)).mpr (thermal_le_lt w uv ve)⟩
  intro cofinal g pg
  obtain ⟨n,cn,gn⟩ := cofinal g pg
  have nz := ((ro_pos_iff w).mpr (ro_trans w ((ro_pos_iff w).mp pg) gn)).2
  obtain ⟨V',run⟩ := thermal_retention_exists K L (SameRow Q o) cn
  obtain ⟨_,d,_,u,p,_,_,le,_,top,_,_,_,_,_,_,mp,pp,hit,_,least,_⟩ :=
    thermal_retained_contact w ee k' l' nz run
  obtain ⟨v,gp,_⟩ := am_total w (am_star_axis w (ro_self w pg.1)) p
  have ve := (ro_dilate w pp (aq_comm w gp (ad_axis w (am_reverse w mp)))
    (am_reverse w mp)).mp (thermal_strict_weak w gn le)
  exact ⟨n,V',d,u,p,v,nz,run,top.1,hit,least.2.1,gp,ve⟩

#print axioms thermal_contact_cofinal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
