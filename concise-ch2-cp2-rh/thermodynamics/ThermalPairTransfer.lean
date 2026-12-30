import ThermalPairSpreads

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

/-- With mutual inverses, the sum on one side is the product
    on that side times the sum on the other side. -/
theorem thermal_inverse_sum (w : rw_marked Q e o f M D P)
    (xu : am_mul Q e o x u e) (yv : am_mul Q e o y v e)
    (xy : am_mul Q e o x y F) (uv : IntrinsicSum Q u v i)
    (add : IntrinsicSum Q x y j) : am_mul Q e o F i j := by
  have ry := ad_axis w yv
  have rx := ad_axis w xu
  have fy := am_compose w (aq_comm w xy ry) xu (am_one_right w ry)
  have fx := am_compose w xy yv (am_one_right w rx)
  obtain ⟨l,fl,_⟩ := am_total w (ad_axis w fx) i
  exact am_move w fl am_refl am_refl ((an_group w).single
    (ag_distrib w uv fy fx fl) (an_swap w add))

/-- The two reciprocal first radii determine the first product.
    Clear the denominator m before comparing representatives. -/
theorem thermal_pair_first (w : rw_marked Q e o f M D P)
    (mp : am_mul Q e o m p e) (em : IntrinsicSum Q e m x)
    (ep : IntrinsicSum Q e p y) (xy : am_mul Q e o x y F) :
    ∃ l, am_mul Q e o m F l ∧ am_mul Q e o x x l := by
  obtain ⟨j,mj,_⟩ := am_total w (ad_axis w mp) y
  have jm := ag_distrib w ep (am_one_right w (ad_axis w mp)) mp mj
  have my := am_move w mj am_refl am_refl ((an_group w).single jm (an_swap w em))
  obtain ⟨l,ml,_⟩ := am_total w (ad_axis w mp) F
  exact ⟨l,ml,raq_cross w my xy ml⟩

/-- Return from spreads to the two products F and G. Keep the two
    inverse products as witnesses for subsequent order comparisons. -/
theorem thermal_pair_transfer (w : rw_marked Q e o f M D P)
    (rs : Aligned Q e s) (uf : am_mul Q e o F u e) (vg : am_mul Q e o G v e)
    (cu : am_mul Q e o c u h) (sh : IntrinsicSum Q s h t)
    (dv : am_mul Q e o d v t) :
    ∃ b l z, am_mul Q e o s F b ∧ IntrinsicSum Q b c l ∧
      am_mul Q e o l G z ∧ am_mul Q e o d F z := by
  have rf := ad_axis w uf
  obtain ⟨b,fb,_⟩ := am_total w rf s
  obtain ⟨l,fl,_⟩ := am_total w rf t
  have fc := raq_cross w cu uf (am_one_right w (ad_axis w cu))
  have bc := ag_distrib w sh fb fc fl
  obtain ⟨z,df,_⟩ := am_total w (ad_axis w dv) F
  have tg := am_compose w dv (am_reverse w vg) (am_one_right w (ad_axis w dv))
  have lg := am_compose w fl tg (aq_comm w df rf)
  exact ⟨b,l,z,aq_comm w fb rs,bc,lg,df⟩

#print axioms thermal_inverse_sum
#print axioms thermal_pair_first
#print axioms thermal_pair_transfer
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
