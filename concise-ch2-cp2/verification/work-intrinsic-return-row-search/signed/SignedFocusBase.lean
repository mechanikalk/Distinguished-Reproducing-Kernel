import SignedColData

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

/-- Start with a single ray, ordinary placements there, and the
    image of a blank under one symmetry of collinearity. -/
def hs_focus (Q : X → X → Prop) (e o : X) :=
  (∀ x y, Q x y → Q y x) ∧ Origin Q o ∧
  (∀ {a}, Aligned Q e a → SameRow Q o a ∨ ∃ H G, pmv_pair Q H G ∧ H e a) ∧
  (∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a) ∧
  ∃ G w z, hs_col_action Q G ∧ G o w ∧ ¬ Aligned Q w z

/-- A point outside the image direction rules out a collapsed
    reference ray even before forward placements are reversible. -/
theorem hs_focus_off (s : hs_focus Q e o) : ¬ ∀ x, Aligned Q e x := by
  obtain ⟨_,w,z,_,_,off⟩ := s.2.2.2.2
  intro all
  rcases s.2.2.1 (all w) with row|⟨_,_,h,ew⟩
  · exact off (hs_col_blank (fun t q => s.2.1 t ((row t).mpr q)) z)
  exact off (total_aligned_flip ((h.1.2.2 ew z).mp (total_aligned_flip (all z))))

theorem hs_focus_live (s : hs_focus Q e o) : ¬ Origin Q e :=
  fun z => hs_focus_off s (hs_col_blank z)

theorem hs_focus_axis (s : hs_focus Q e o) (ea : Aligned Q e a) :
    Origin Q a ∨ ∃ H G, sc_pair Q H G ∧ H e a := by
  rcases s.2.2.1 ea with row|⟨H,G,h,ew⟩
  · exact .inl (fun t q => s.2.1 t ((row t).mpr q))
  exact .inr ⟨H,G,rw_motion_reflect s.1 s.2.2.1 (hs_focus_off s) h,ew⟩

/-- If x can be brought onto the ray, the same is true for each
    of its contacts. A paired action changes the contact level. -/
theorem hs_focus_neighbor (s : hs_focus Q e o)
    (pos : ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a) (yx : Q y x) :
    ∃ a V, Bridge Q Q V ∧ V y a ∧ Aligned Q e a := by
  obtain ⟨a,V,d,xa,ea⟩ := pos
  obtain ⟨b,yb⟩ := d.left y
  have ba := (d.edge yb xa).mp yx
  obtain ⟨_,_,p,ea'⟩ := (hs_focus_axis s ea).resolve_left (fun z => z b (s.1 _ _ ba))
  have loc : ∀ t, Q t e →
      ∃ c D, Bridge Q Q D ∧ D t c ∧ ∃ H J, sc_pair Q H J ∧ H e c := by
    intro t te
    obtain ⟨c,D,h,tc,ec⟩ := s.2.2.2.1 t te
    exact ⟨c,D,h,tc,(hs_focus_axis s ec).resolve_left
      (fun z => (h.origin tc).mpr z e te)⟩
  obtain ⟨c,D,h,bc,ec⟩ := lc_touch s.1 loc p ea' ba
  exact ⟨c,_,bridge_chain d h,⟨b,yb,bc⟩,ec⟩

/-- Every triple with two copies of the blank holds. At its
    image w this says every x is aligned with w or shares a contact
    with w. First use x = e to place w. Then place all x. -/
theorem hs_focus_turn (s : hs_focus Q e o) (x : X) :
    ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a := by
  obtain ⟨G,w,z,g,ow,off⟩ := s.2.2.2.2
  have nw : ¬ Origin Q w := fun h => off (hs_col_blank h z)
  have fan (u : X) : Aligned Q w u ∨ ∃ t, Q w t ∧ Q u t := by
    obtain ⟨v,vu⟩ := g.2.1 u
    have triple := (g.2.2 ow ow vu).mp ((hs_col_pivot s.2.1).mpr (hs_col_blank s.2.1 v))
    rcases hs_col_read.mp triple with ⟨_,wu,_⟩|⟨t,wt,_,ut⟩
    · exact .inl wu
    exact .inr ⟨t,wt,ut⟩
  have base : ∃ a V, Bridge Q Q V ∧ V w a ∧ Aligned Q e a := by
    rcases fan e with we|⟨t,wt,et⟩
    · exact ⟨w,Eq,⟨fun a => ⟨a,rfl⟩,fun a => ⟨a,rfl⟩,
        by rintro _ _ _ _ rfl rfl; exact Iff.rfl⟩,rfl,total_aligned_flip we⟩
    exact hs_focus_neighbor s (s.2.2.2.1 t (s.1 _ _ et)) wt
  rcases fan x with wx|⟨t,wt,xt⟩
  · obtain ⟨a,V,d,way,ea⟩ := base
    obtain ⟨_,_,p,step⟩ := (hs_focus_axis s ea).resolve_left
      (fun h => nw ((d.origin way).mpr h))
    obtain ⟨b,xb⟩ := d.left x
    have ab := (ir_aligned d way xb).mp wx
    exact ⟨b,V,d,xb,total_aligned_flip ((p.1.2.2 step b).mpr (total_aligned_flip ab))⟩
  exact hs_focus_neighbor s (hs_focus_neighbor s base (s.1 _ _ wt)) xt

#print axioms hs_focus
#print axioms hs_focus_off
#print axioms hs_focus_live
#print axioms hs_focus_axis
#print axioms hs_focus_neighbor
#print axioms hs_focus_turn
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
