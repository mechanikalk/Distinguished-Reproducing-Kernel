import ParticlePartnerReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P F' R' : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h j k p q r s t : X}

/-- The action on the second frame coordinate multiplies the chart
    coefficients by the successive powers of its scalar. Compare this
    pullback with a single scaling of the entire section. Completeness
    of the chart extends the comparison off the unit slice. -/
theorem particle_line_chart (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (order : SectionOrder Q e o K j) (sf : PowerSpace Q e o K j F')
    (chart : SectionChart Q e o f F' a b c d)
    (kr : TableAction K R') (lr : TableAction L R')
    (act : ∀ x z a b c, R' x z → FramePoint Q e o f x a b →
      am_mul Q e o s b c → FramePoint Q e o f z a c)
    (rs : Aligned Q e s) (ss : am_mul Q e o s s p) (sp : am_mul Q e o s p q)
    (rh : Aligned Q e h) :
    (∀ x y u v, R' x y → F' x u → F' y v → am_mul Q e o h u v) ↔
      (am_mul Q e o h a a ∧
        (∃ z, am_mul Q e o s b z ∧ am_mul Q e o h b z) ∧
        (∃ z, am_mul Q e o p c z ∧ am_mul Q e o h c z) ∧
        (∃ z, am_mul Q e o q d z ∧ am_mul Q e o h d z)) := by
  have space := particle_power_space w kc lp j
  obtain ⟨G',sg,pull⟩ := particle_space_pull space kr lr sf
  have pulled : ∀ B C D, am_mul Q e o s b B → am_mul Q e o p c C → am_mul Q e o q d D →
      SectionChart Q e o f G' a B C D := by
    intro B C D sb pc qd i x point
    obtain ⟨y,xy⟩ := kr.total x
    obtain ⟨l,si,_⟩ := am_total w rs i
    obtain ⟨z,fz,ray⟩ := chart l y (act x y e i l xy point si)
    exact ⟨z,(pull x y z xy).mpr fz,
      particle_dilate w ss sp sb pc qd point.2.1 (aq_comm w si point.2.1) ray⟩
  constructor
  · intro gain
    obtain ⟨A,ha,_⟩ := am_total w rh a
    obtain ⟨B,hb,_⟩ := am_total w rh b
    obtain ⟨C,hc,_⟩ := am_total w rh c
    obtain ⟨D,hd,_⟩ := am_total w rh d
    have measured : SectionChart Q e o f G' A B C D := by
      intro i x point
      obtain ⟨y,xy⟩ := kr.total x
      obtain ⟨u,fu,ray⟩ := chart i x point
      obtain ⟨v,fv⟩ := (particle_span w kc two three sf.1 y).1
      exact ⟨v,(pull x y v xy).mpr fv,particle_ray_scale w ray ha hb hc hd (gain x y u v xy fu fv)⟩
    obtain ⟨_,sb,_⟩ := am_total w rs b
    obtain ⟨_,pc,_⟩ := am_total w (am_closed w ss rs) c
    obtain ⟨_,qd,_⟩ := am_total w (am_closed w sp (am_closed w ss rs)) d
    obtain ⟨aa,bb,cc,dd⟩ := particle_chart_unique w kc two three sg.1 measured (pulled _ _ _ sb pc qd)
    exact ⟨am_move w ha am_refl am_refl aa,⟨_,sb,am_move w hb am_refl am_refl bb⟩,
      ⟨_,pc,am_move w hc am_refl am_refl cc⟩,⟨_,qd,am_move w hd am_refl am_refl dd⟩⟩
  rintro ⟨ha,⟨B,sb,hb⟩,⟨C,pc,hc⟩,⟨D,qd,hd⟩⟩ x y u v xy fu fv
  have scaled := space.2.1.1 h F' rh sf
  obtain ⟨_,_,_,_,_,_,_,_,known,_,test⟩ := particle_chart_complete w kc two three four order sg.1 sg.2
  have rows := particle_chart_unique w kc two three sg.1 known (pulled B C D sb pc qd)
  have same := (test _ scaled.1 scaled.2 a B C D (particle_chart_scale w chart ha hb hc hd)).mpr rows
  obtain ⟨u',fu',hu⟩ := (same x v).mp ((pull x y v xy).mpr fv)
  exact am_move w hu am_refl (particle_section_single w kc two three sf.1 fu' fu) am_refl

#print axioms particle_line_chart
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
