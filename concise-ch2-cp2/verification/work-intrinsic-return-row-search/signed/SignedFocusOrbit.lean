import SignedFocusBase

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

theorem hs_focus_path (s : hs_focus Q e o) (nx : ¬ Origin Q x) :
    ∃ D H G a, Bridge Q Q D ∧ D x a ∧ sc_pair Q H G ∧ H e a := by
  obtain ⟨a,D,d,xa,ea⟩ := hs_focus_turn s x
  obtain ⟨H,G,h,u⟩ := (hs_focus_axis s ea).resolve_left (fun z => nx ((d.origin xa).mpr z))
  exact ⟨D,H,G,a,d,xa,h,u⟩

theorem hs_focus_status (s : hs_focus Q e o) (x : X) :
    Origin Q x ∨ ¬ Origin Q x := by
  obtain ⟨a,_,d,xa,ea⟩ := hs_focus_turn s x
  rcases hs_focus_axis s ea with blank|⟨_,_,p,pa⟩
  · exact .inl ((d.origin xa).mpr blank)
  exact .inr (fun h => (hs_focus_live s) ((sc_origin p pa).mpr ((d.origin xa).mp h)))

theorem hs_focus_orbit (s : hs_focus Q e o)
    (nx : ¬ Origin Q x) (ny : ¬ Origin Q y) (al : Aligned Q x y) :
    ∃ U V, sc_pair Q U V ∧ U x y := by
  obtain ⟨a,_,d,xa,ea⟩ := hs_focus_turn s x
  obtain ⟨b,yb⟩ := d.left y
  obtain ⟨_,_,m,u⟩ := (hs_focus_axis s ea).resolve_left (fun z => nx ((d.origin xa).mpr z))
  have ab := (ir_aligned d xa yb).mp al
  have eb := total_aligned_flip ((m.1.2.2 u b).mpr (total_aligned_flip ab))
  obtain ⟨_,_,n,v⟩ := (hs_focus_axis s eb).resolve_left (fun z => ny ((d.origin yb).mpr z))
  exact ⟨_,_,ir_pair d.flip (sc_join (rb_shift_back m) n),a,b,xa,yb,e,u,v⟩

theorem hs_focus_join (s : hs_focus Q e o) (ny : ¬ Origin Q y)
    (xy : Aligned Q x y) (yz : Aligned Q y z) : Aligned Q x z := by
  rcases hs_focus_status s x with blank|nx
  · exact hs_col_blank blank z
  obtain ⟨_,_,h,u⟩ := hs_focus_orbit s nx ny xy
  exact total_aligned_flip ((h.1.2.2 u z).mpr (total_aligned_flip yz))

/-- A point outside one live direction gives a witness outside
    any other direction by two changes of coordinates. -/
theorem hs_focus_outside (s : hs_focus Q e o) (nx : ¬ Origin Q x) :
    ∃ y, ¬ Aligned Q x y := by
  obtain ⟨_,w,z,_,_,off⟩ := s.2.2.2.2
  obtain ⟨_,_,_,a,d,way,p,ea⟩ := hs_focus_path s (x := w) (fun h => off (hs_col_blank h z))
  obtain ⟨_,_,_,b,g,xb,q,eb⟩ := hs_focus_path s nx
  obtain ⟨t,zt⟩ := d.left z
  obtain ⟨y,yt⟩ := g.right t
  refine ⟨y,?_⟩
  intro xy
  have tb := total_aligned_flip ((ir_aligned g xb yt).mp xy)
  have te := (q.1.2.2 eb t).mpr tb
  exact off ((ir_aligned d way zt).mpr (total_aligned_flip ((p.1.2.2 ea t).mp te)))

#print axioms hs_focus_path
#print axioms hs_focus_status
#print axioms hs_focus_orbit
#print axioms hs_focus_join
#print axioms hs_focus_outside
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
