import BClReturn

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

/-- In the balance px + y = s the bound s ≤ qr ≤ q|x|, with
    two copies of q fitting in p, leaves at least q|x| after
    subtracting s. The resulting magnitude covers both s and |x|. -/
theorem bpy_signs (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (hq : rc_count Q e o q)
    (hR : rc_count Q e o r) (hS : rc_count Q e o s)
    (pos : Within Q e o e q)
    (gap : ∃ t, rc_count Q e o t ∧ IntrinsicSum Q q q t ∧ Within Q e o t p)
    (qs : am_mul Q e o q r v) (le : Within Q e o s v)
    (ux : am_mul Q e o p x u) (step : IntrinsicSum Q u y s)
    (large : (rc_count Q e o x ∧ Within Q e o r x) ∨
      (∃ a, rc_count Q e o a ∧ IntrinsicSum Q x a o ∧ Within Q e o r a)) :
    ((rc_count Q e o y ∧ Within Q e o s y) ∨
      (∃ a, rc_count Q e o a ∧ IntrinsicSum Q y a o ∧ Within Q e o s a)) ∧
    ((∃ a, rc_count Q e o a ∧ IntrinsicSum Q x a o ∧ rc_count Q e o y ∧ Within Q e o a y) ∨
      (∃ a, rc_count Q e o a ∧ IntrinsicSum Q y a o ∧ rc_count Q e o x ∧ Within Q e o x a)) := by
  have grp := an_group w
  obtain ⟨t,ht,qq,tp⟩ := gap
  rcases large with ⟨hx,rx⟩|⟨a,ha,xa,_⟩
  · obtain ⟨z,qx,_⟩ := am_total w (cd_axis w hq) x
    obtain ⟨d,hd,vd⟩ := be_mono w hq rx qs qx
    have hz := count_add w (count_mul w hq hR qs) hd vd
    have sz := within_trans w le ⟨d,hd,vd⟩
    have xz := be_mono w hx pos (am_one_right w (cd_axis w hx)) (aq_comm w qx (cd_axis w hx))
    obtain ⟨g,_,tx⟩ := cd_mul w ht hx
    have zz := ad_right w grp qq qx qx tx
    have gu := be_mono w hx tp (aq_comm w tx (cd_axis w hx)) (aq_comm w ux (cd_axis w hx))
    obtain ⟨i,zs⟩ := grp.reversible.toProbeSum.total z s
    have ig := bds_harmonic_add w (bo_inside w) sz zs zz
    obtain ⟨a,ya⟩ := grp.reversible.onto y o
    have za := be_skip w zs (an_swap w (ro_back w step ya)) (within_trans w ig gu)
    obtain ⟨b,hb,zb⟩ := id za
    have ha := count_add w hz hb zb
    exact ⟨.inr ⟨a,ha,ya,within_trans w sz za⟩,.inr ⟨a,ha,ya,hx,within_trans w xz za⟩⟩
  obtain ⟨i,hi,pa⟩ := cd_mul w hp ha
  have ui := ag_distrib w xa ux pa (am_zero_right w (cd_axis w hp))
  have si := ro_back w (an_swap w step) ui
  have hy := count_add w hS hi si
  have ep := within_trans w pos (within_trans w ⟨q,hq,qq⟩ tp)
  have ai := be_mono w ha ep (am_one_right w (cd_axis w ha)) (aq_comm w pa (cd_axis w ha))
  exact ⟨.inl ⟨hy,i,hi,si⟩,.inl ⟨a,ha,xa,hy,within_trans w ai ⟨s,hS,an_swap w si⟩⟩⟩

#print axioms bpy_signs
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
