import BCvTotal

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- Each of the two sides bounds one signed displacement from p. -/
theorem bcv_upper (w : rw_marked Q e o f M D P)
    (side : BCvSide Q e o u v b c d) (pb : SameRow Q p b)
    (pa : IntrinsicSum Q p a c) (va : am_mul Q e o v a z)
    (ud : am_mul Q e o u d y) : Within Q e o z y := by
  obtain ⟨x,t,s,r,vc,vb,us,ts,le⟩ := side
  have vp := am_move w vb am_refl (am_rev pb) am_refl
  have ty := (ag_rows w am_refl (am_congr w us ud am_refl am_refl) am_refl).mp ts
  exact be_skip w (an_swap w (ag_distrib w pa vp va vc)) (an_swap w ty) le

/-- At the end both single scans have size p. Their complements
    therefore reverse the sign of the displacement, with unchanged cost. -/
theorem bcv_signs (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (ha : Whole Q e o a) (two : IntrinsicSum Q e e u)
    (hv : rc_count Q e o v) (ca : IntrinsicSum Q c a p)
    (cost : BCvBalance Q e o u v p p c d p)
    (va : am_mul Q e o v a z) (ud : am_mul Q e o u d y) : Box Q e o z y := by
  obtain ⟨left,b,t,i,j,pb,ct,ui,uj,right⟩ := cost
  have grp := an_group w
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  have plus := grp.reversible.toProbeSum.total
  have pe := am_one_right w (cd_axis w hp)
  have pp := ag_distrib w two pe pe (aq_comm w ui (cd_axis w hp))
  have pp' := ag_distrib w two pe pe (aq_comm w uj (cd_axis w hp))
  have same := grp.cancel pp pb am_refl
  obtain ⟨s,ps⟩ := plus p a
  have sc := defect_assoc w ps (an_swap w ca) pp'
  have pt := (ag_rows w am_refl am_refl (grp.cancel (an_swap w sc) ct am_refl)).mp ps
  obtain ⟨r,ar⟩ := grp.reversible.onto a o
  obtain ⟨x,vr,_⟩ := am_total w (cd_axis w hv) r
  have zx := ag_distrib w ar va vr (am_zero_right w (cd_axis w hv))
  exact bds_box w (whole_mul w (.inl hv) ha va) zx
    (bcv_upper w right same pt va ud)
    (bcv_upper w left am_refl (defect_assoc w ca ar (zero c).2) vr ud)

#print axioms bcv_upper
#print axioms bcv_signs
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
