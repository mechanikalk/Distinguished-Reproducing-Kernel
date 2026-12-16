import SignedFocusOrbit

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

/-- A common contact may travel by a different relation from
    the three points. Only the first relation has to carry alignment. -/
theorem hs_focus_action
    (left : ∀ x, ∃ y, H x y) (right : ∀ y, ∃ x, H x y)
    (cols : ∀ x, ∃ y, G x y) (back : ∀ y, ∃ x, G x y)
    (edge : ∀ {x y a b}, H x a → G y b → (Q x y ↔ Q a b))
    (line : ∀ {x y a b}, H x a → H y b → (Aligned Q x y ↔ Aligned Q a b)) :
    hs_col_action Q H := by
  refine ⟨left,right,?_⟩
  intro x y z a b c xa yb zc
  apply hs_col_read.trans
  apply Iff.trans _ hs_col_read.symm
  constructor
  · rintro (⟨xy,xz,yz⟩|⟨t,xt,yt,zt⟩)
    · exact .inl ⟨(line xa yb).mp xy,(line xa zc).mp xz,(line yb zc).mp yz⟩
    obtain ⟨u,tu⟩ := cols t
    exact .inr ⟨u,(edge xa tu).mp xt,(edge yb tu).mp yt,(edge zc tu).mp zt⟩
  rintro (⟨ab,ac,bc⟩|⟨u,au,bu,cu⟩)
  · exact .inl ⟨(line xa yb).mpr ab,(line xa zc).mpr ac,(line yb zc).mpr bc⟩
  obtain ⟨t,tu⟩ := back u
  exact .inr ⟨t,(edge xa tu).mpr au,(edge yb tu).mpr bu,(edge zc tu).mpr cu⟩

theorem hs_focus_bridge (d : Bridge Q Q D) : hs_col_action Q D :=
  hs_focus_action d.left d.right d.left d.right d.edge (fun xy uv => ir_aligned d xy uv)

theorem hs_focus_pair (h : sc_pair Q H G) : hs_col_action Q H := by
  apply hs_focus_action h.1.1 h.1.2.1 h.2.1.1 h.2.1.2.1 h.2.2
  intro x y a b xa yb
  have step : Aligned Q x y ↔ Aligned Q a y :=
    ⟨fun xy => total_aligned_flip ((h.1.2.2 xa y).mp (total_aligned_flip xy)),
     fun ay => total_aligned_flip ((h.1.2.2 xa y).mpr (total_aligned_flip ay))⟩
  exact step.trans (h.1.2.2 yb a)

theorem hs_focus_place (s : hs_focus Q e o) (nx : ¬ Origin Q x) :
    ∃ G, hs_col_action Q G ∧ G e x := by
  obtain ⟨_,_,_,a,d,xa,h,u⟩ := hs_focus_path s nx
  exact ⟨_,hs_col_chain (hs_focus_pair h) (hs_focus_bridge d.flip),a,u,xa⟩

theorem hs_focus_twins (s : hs_focus Q e o) : hs_col_action Q (SameRow Q) := by
  have twins : Bridge Q Q (SameRow Q) := by
    refine ⟨fun a => ⟨a,fun _ => Iff.rfl⟩,fun a => ⟨a,fun _ => Iff.rfl⟩,?_⟩
    intro a b u v au bv
    exact (au b).trans (rw_column s.1 bv)
  exact hs_focus_bridge twins

theorem hs_focus_hom (s : hs_focus Q e o) (x : X) :
    ∃ G, hs_col_action Q G ∧ G o x := by
  rcases hs_focus_status s x with blank|nx
  · exact ⟨_,hs_focus_twins s,hs_shift_blank s.2.1 blank⟩
  obtain ⟨_,w,z,g,ow,off⟩ := s.2.2.2.2
  obtain ⟨_,first,ew⟩ := hs_focus_place s (x := w) (fun h => off (hs_col_blank h z))
  obtain ⟨_,last,ex⟩ := hs_focus_place s nx
  exact ⟨_,hs_col_chain g (hs_col_chain (hs_col_flip first) last),w,ow,e,ew,ex⟩

theorem hs_focus_fan (s : hs_focus Q e o) (x y : X) : hs_col Q x x y := by
  obtain ⟨_,g,ox⟩ := hs_focus_hom s x
  obtain ⟨v,vy⟩ := g.2.1 y
  exact (g.2.2 ox ox vy).mp ((hs_col_pivot s.2.1).mpr (hs_col_blank s.2.1 v))

theorem hs_focus_meet (s : hs_focus Q e o) (off : ¬ Aligned Q x y) :
    ∃ t, Q x t ∧ Q y t := by
  rcases hs_col_read.mp (hs_focus_fan s x y) with ⟨_,xy,_⟩|⟨t,xt,_,yt⟩
  · exact (off xy).elim
  exact ⟨t,xt,yt⟩

#print axioms hs_focus_action
#print axioms hs_focus_bridge
#print axioms hs_focus_pair
#print axioms hs_focus_place
#print axioms hs_focus_twins
#print axioms hs_focus_hom
#print axioms hs_focus_fan
#print axioms hs_focus_meet
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
