import ThermalRadialCell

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

/-- Reading two factors separately increases the sum of the
    quadrances by their product and decreases the sum of the
    squared radii by their product. -/
theorem thermal_cell_product (w : rw_marked Q e o f M D P)
    (first : RadialCell Q e o h q r) (next : RadialCell Q e o k v s)
    (hk : am_mul Q e o h k H) :
    ∃ a b i j l u, RadialCell Q e o H a b ∧
      am_mul Q e o q v i ∧ am_mul Q e o r s j ∧
      IntrinsicSum Q q v l ∧ IntrinsicSum Q r s u ∧
      IntrinsicSum Q a i l ∧ IntrinsicSum Q u j b ∧
      ro_real_square Q e o i ∧ ro_real_square Q e o j := by
  obtain ⟨_,nq,nr,er,_⟩ := thermal_cell_read w first
  obtain ⟨_,nv,ns,es,_⟩ := thermal_cell_read w next
  obtain ⟨x,t,hx,xx,rd⟩ := first
  obtain ⟨y,z,ky,_,rd'⟩ := next
  obtain ⟨a,b,cell⟩ := thermal_cell_exists w (thermal_realize w hx ky hk)
  obtain ⟨eb,_⟩ := (thermal_cell_iff w).mp cell
  obtain ⟨w',T',hw,ww,read⟩ := cell
  have hz := am_reverse w (radial_inverse w hx rd)
  have kz := am_reverse w (radial_inverse w ky rd')
  obtain ⟨t',tz,_⟩ := am_total w (ad_axis w (am_reverse w hz)) z
  have tt := (am_cancel w (compact_positive w hw).2 (aq_quad w hz kz hk tz am_one_left)
    (am_reverse w (radial_inverse w hw read))).mpr am_refl
  obtain ⟨d,qd,tv,_⟩ := thermal_width w rd rd' read (am_move w tz am_refl am_refl tt)
  obtain ⟨_,qt,_,_⟩ := (zonal_coordinate (sign:=true) w xx am_refl er).mp rd
  obtain ⟨i,qv,_⟩ := am_total w (am_star_axis w (ro_self w nq)) v
  obtain ⟨j,rs,_⟩ := am_total w (am_star_axis w (ro_self w nr)) s
  obtain ⟨l,ql⟩ := (an_group w).reversible.toProbeSum.total q v
  obtain ⟨u,ru⟩ := (an_group w).reversible.toProbeSum.total r s
  have di := ad_right w (an_group w) (an_swap w qt) tv qv am_one_left
  obtain ⟨g,hs,_⟩ := am_total w (ad_axis w hk) s
  have sj := ad_right w (an_group w) er am_one_left rs hs
  have hg := ag_distrib w es (am_one_right w (ad_axis w hk)) hs hk
  have rg := an_swap w (az_difference w hg eb er)
  exact ⟨a,b,i,j,l,u,⟨w',T',hw,ww,read⟩,qv,rs,ql,ru,thermal_regroup w qd di ql,
    thermal_regroup w ru sj rg,ro_product w nq nv qv,ro_product w nr ns rs⟩

#print axioms thermal_cell_product
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
