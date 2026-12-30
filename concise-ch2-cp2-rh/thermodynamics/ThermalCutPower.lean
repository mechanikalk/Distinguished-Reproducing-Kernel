import ThermalFarTransfer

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

/-- For a<2b the multiplier itself is cofinal on outputs.
    Squaring cancels the amplitude and gives R²=d^(2b−a). -/
theorem thermal_cut_power (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (bn : IntrinsicSum Q b b n) (an : ro_less Q e o a n)
    (kd : K x x d) (ed : ro_less Q e o e d)
    (step : WeightedStep Q e o K L a b x y q R S V)
    (pm : ro_positive Q e o m) (mm : am_mul Q e o m m t) (td : ro_less Q e o t d) :
    ro_less Q e o m R := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,p,_,v,rx,_,px,_,_,_,_,db,_,pb,pa,ve,_,_⟩ := step
  have db' := rpow_base w db ((compact_entries w k').2.1 _ _ _ _ rx.2.2.1 kd)
  have cb := rpow_count db
  obtain ⟨g,cg,ng,ag⟩ := (roc_gap w (rpow_count pa) (count_add w cb cb bn)).mp an
  obtain ⟨pp,j,pj,jd⟩ := (thermal_amplitude w k' kd).2 p px
  obtain ⟨u,ru,pu,_⟩ := rpow_total w pa.1 cg
  obtain ⟨k,_,jb,_⟩ := rpow_total w (ad_axis w jd) cb
  have pn := rpow_add w pb pb bn ((rpow_product w pj pb pb).mp jb)
  have uv := (rpow_add_iff w pu pa (an_swap w ag)).mp pn
  have ke := (rpow_product w jd jb db').mp (rpow_unit w cb)
  obtain ⟨h,uh,_⟩ := am_total w ru R
  have ur := am_move w uh am_refl am_refl (am_rev (am_assoc w uv ve ke uh))
  have pos := rpow_positive w pp pu
  have pr := inverse_positive w pos ur
  obtain ⟨l,uu,_⟩ := am_total w ru u
  obtain ⟨c,rr,_⟩ := am_total w (ad_axis w (am_reverse w ur)) R
  obtain ⟨F,_,dg,_⟩ := rpow_total w db'.1 cg
  have lf := (rpow_product w jd ((rpow_product w pj pu pu).mpr uu) dg).mp (rpow_unit w cg)
  have eq := (am_cancel w (ro_times w pos pos uu).2 lf (aq_quad w ur ur uu rr am_one_left)).mpr am_refl
  have tc := ro_lt_rows w (thermal_strict_weak w td (thermal_power_base_le w ed dg ng)) am_refl eq
  rcases ro_total w (ro_self w pm.1) (ro_self w pr.1) with mr|mr|rm
  · exact False.elim (ro_strict w tc (am_congr w mm rr mr mr))
  · exact mr
  exact False.elim (ro_reverse w tc (thermal_positive_product_lt w pr pr rm rm rr mm))

#print axioms thermal_cut_power
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
