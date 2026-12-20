import ThermalProjectionGrid
import ThermalPairShells
import ThermalLabelsFixed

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

/-- A reading on the actual partner sphere. The conversion t from
    compact to open squared radii is used on the projection as well. -/
def PartnerProjection (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (U' : X → Prop) (q t z a : X) : Prop :=
  MatchedRows Q e o K L U' z ∧ ap_value Q e o z z q ∧
    ∃ u v, ap_value Q e o z e u ∧ ap_value Q e o u u v ∧ am_mul Q e o t a v

theorem thermal_projection_transfer (w : rw_marked Q e o f M D P)
    (pt : ro_positive Q e o t) (ph : ro_positive Q e o h)
    (ht : am_mul Q e o h t e) (tm : am_mul Q e o t m q)
    {U' : X → Prop} (sphere : ∀ y, ap_value Q e o y y q → MatchedRows Q e o K L U' y) :
    ShellProjection Q e o m a ↔ ∃ z, PartnerProjection Q e o K L U' q t z a := by
  constructor
  · intro read
    obtain ⟨na,le⟩ := (thermal_projection_iff w).mp read
    obtain ⟨v,ta,_⟩ := am_total w (ad_axis w tm) a
    have vq := thermal_le_scale w pt.1 le ta tm
    obtain ⟨z,u,zz,zu,uu⟩ := (thermal_projection_iff w).mpr ⟨ro_product w pt.1 na ta,vq⟩
    exact ⟨z,sphere z zz,zz,u,v,zu,uu,ta⟩
  rintro ⟨z,_,zz,u,v,zu,uu,ta⟩
  obtain ⟨nv,le⟩ := (thermal_projection_iff w).mp ⟨z,u,zz,zu,uu⟩
  obtain ⟨_,hv,_⟩ := am_total w (ad_axis w ht) v
  obtain ⟨_,hq,_⟩ := am_total w (ad_axis w ht) q
  have ha := am_move w hv am_refl am_refl (am_rev (am_assoc w ht ta am_one_left hv))
  have hm := am_move w hq am_refl am_refl (am_rev (am_assoc w ht tm am_one_left hq))
  exact (thermal_projection_iff w).mpr ⟨ro_product w ph.1 nv ha,thermal_le_scale w ph.1 le ha hm⟩

/-- A retained input at squared radius m can only give projection m.
    Each ordered pair counted on the complete shell occurs among the
    partner cells actually evaluated, including both boundary readings. -/
theorem thermal_census_cells (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (sol : rax_solution Q e K L) {U' : X → Prop}
    (run : RetentionAfter Q e o K L (SameRow Q o) i U')
    (peak : RadiusPeak Q e o U' x m) (em : IntrinsicSum Q e m h)
    (qt : IntrinsicSum Q q t e) (ht : am_mul Q e o h t e) :
    (∀ y u a, U' y → ap_value Q e o y y m → ap_value Q e o y e u →
      ap_value Q e o u u a → SameRow Q a m) ∧
    ∀ a b, ShellReports Q e o m a b ↔ rc_count Q e o a ∧ rc_count Q e o b ∧
      ∃ y z g, PartnerProjection Q e o K L U' q t y a ∧ PartnerProjection Q e o K L U' q t z b ∧
        L y z g ∧ RetainedRows Q e o K L U' g := by
  constructor
  · intro y u a uy yy yu uu
    obtain ⟨_,axis,_,_,reached,_⟩ := thermal_labels_fixed w kc lp sol
    have eq := ap_unique w yu (ap_scalar w (axis y (reached y ⟨i,U',run,uy⟩)))
    exact ap_unique w (ap_compat w uu eq eq am_refl) yy
  have ph := ro_rise w (ro_diag w peak.2.1) (ro_unit w) (an_swap w em)
  obtain ⟨_,p,v,_,pv,pv',vm,sphere⟩ := thermal_pair_sphere w kc lp peak.1 peak.2.1
  obtain ⟨_,vh,_⟩ := am_total w (ad_axis w vm) h
  have ve := am_move w vh am_refl am_refl ((an_group w).single
    (ag_distrib w em (am_one_right w (ad_axis w vm)) vm vh) (an_swap w pv))
  have vt := (am_cancel w ph.2 (aq_comm w ve (ad_axis w ht)) ht).mpr am_refl
  have pq := (an_group w).cancel ((ag_rows w vt am_refl am_refl).mp (an_swap w pv))
    (an_swap w qt) am_refl
  have all : ∀ y, ap_value Q e o y y q → MatchedRows Q e o K L U' y :=
    fun y yy => sphere y (ap_compat w yy am_refl am_refl (am_rev pq))
  have compare := fun a => thermal_projection_transfer (a:=a) w (ro_pos_transfer w pv' vt)
    ph ht (am_move w vm vt am_refl pq) all
  intro a b
  constructor
  · rintro ⟨ca,cb,left,right⟩
    obtain ⟨y,py⟩ := (compare a).mp left
    obtain ⟨z,pz⟩ := (compare b).mp right
    obtain ⟨g,hit,_⟩ := (ac_total w y z).2
    have cell := (lp y z g).mpr hit
    exact ⟨ca,cb,y,z,g,py,pz,cell,.inr (.inr ⟨y,z,py.1,pz.1,cell⟩)⟩
  rintro ⟨ca,cb,y,z,_,left,right,_⟩
  exact ⟨ca,cb,(compare a).mpr ⟨y,left⟩,(compare b).mpr ⟨z,right⟩⟩

#print axioms PartnerProjection
#print axioms thermal_projection_transfer
#print axioms thermal_census_cells
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
