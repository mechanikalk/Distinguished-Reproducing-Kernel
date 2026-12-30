import SignedExactMiddle
import SignedUnitBound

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

/-- A collinearity motion can take the blank and the reference to
    any two distinguishable rows, in the specified order. -/
theorem hs_recenter_pair (s : hs_focus Q e o) (diff : ¬ SameRow Q x y) :
    ∃ G, hs_col_action Q G ∧ G o x ∧ G e y := by
  obtain ⟨_,g,ox⟩ := hs_focus_hom s x
  obtain ⟨b,by'⟩ := g.2.1 y
  have nb : ¬ Origin Q b := fun z =>
    diff ((hs_focus_transport s g ox by').mp (hs_shift_blank s.2.1 z))
  obtain ⟨_,_,_,a,d,ba,h,ea⟩ := hs_focus_path s nb
  obtain ⟨i,oi⟩ := h.1.1 o
  obtain ⟨j,ji⟩ := d.right i
  have blank := (d.origin ji).mpr ((sc_origin h oi).mp s.2.1)
  exact ⟨_,hs_col_chain (hs_col_chain (hs_focus_pair h) (hs_focus_bridge d.flip))
    (hs_col_chain (hs_focus_twins s) g),
    ⟨j,⟨i,oi,ji⟩,o,hs_shift_blank blank s.2.1,ox⟩,
    b,⟨a,ea,ba⟩,b,am_refl,by'⟩

/-- With just one aligned contact, there are contacting pairs both
    on and off a common ray, with different rows in each pair. -/
theorem hs_recenter_contacts (s : hs_focus Q e o)
    (hit : ∃ x y, Aligned Q x y ∧ Q x y) :
    (∃ x y, Q x y ∧ Aligned Q x y ∧ ¬ SameRow Q x y) ∧
      ∃ u v, Q u v ∧ ¬ Aligned Q u v := by
  have live := hs_focus_live s
  obtain ⟨a,b,ae,be,ab⟩ := hs_focus_wide s hit live
  have crossing : ∃ x, Q x e ∧ ¬ Aligned Q x e := by
    rcases hs_focus_split s a e with al|miss
    · exact ⟨b,be,fun bl => ab (ge_touch (hs_focus_join s live al
        (total_aligned_flip bl)) ae be)⟩
    exact ⟨a,ae,miss⟩
  obtain ⟨u,ue,off⟩ := crossing
  refine ⟨?_,u,e,ue,off⟩
  obtain ⟨x,ux,hx⟩ := hs_focus_axial s hit (k := u) (fun z => z e ue)
  obtain ⟨y,ey,hy⟩ := hs_focus_axial s hit live
  rcases hs_focus_decide s u x with same|apart
  · rcases hs_focus_decide s e y with eq|diff
    · have sep : ¬ SameRow Q u e := fun h => off (rw_line.mp (.inl h))
      exact (sep (hs_focus_unique s sep ((rw_column s.1 same).mpr hx)
        (s.1 _ _ ue) ue ((rw_column s.1 eq).mpr hy))).elim
    exact ⟨e,y,hy,ey,diff⟩
  exact ⟨u,x,hx,ux,apart⟩

/-- Preserve one actual contact while changing whether its endpoints
    lie on a common ray. The symmetry is of collinearity throughout. -/
theorem hs_recenter_event (s : hs_focus Q e o)
    (hit : ∃ x y, Aligned Q x y ∧ Q x y) :
    ∃ G x y u v, hs_col_action Q G ∧ G x u ∧ G y v ∧
      Q x y ∧ Q u v ∧ Aligned Q x y ∧ ¬ Aligned Q u v := by
  obtain ⟨⟨x,y,xy,al,diff⟩,u,v,uv,off⟩ := hs_recenter_contacts s hit
  obtain ⟨_,g,ox,ey⟩ := hs_recenter_pair s diff
  obtain ⟨_,h,ou,ev⟩ := hs_recenter_pair s (x := u) (y := v)
    (fun same => off (rw_line.mp (.inl same)))
  exact ⟨_,x,y,u,v,hs_col_chain (hs_col_flip g) h,⟨o,ox,ou⟩,⟨e,ey,ev⟩,xy,uv,al,off⟩

/-- An observable change anywhere forces the center to move. Use
    the reference column and one placement to send its image to e.
    Neither a given outside point at e nor a chosen translation is needed. -/
theorem hs_recenter_move (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (turn : ∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a)
    (joint : hs_rectangle Q e) (g : hs_col_action Q G)
    (xu : G x u) (yv : G y v) (al : Aligned Q x y) (off : ¬ Aligned Q u v) :
    hs_focus Q e o ∧ ∃ H, hs_col_action Q H ∧ H o e := by
  obtain ⟨w,ow⟩ := g.1 o
  have nw : ¬ Origin Q w := fun h =>
    off ((hs_col_pivot h).mp ((g.2.2 ow xu yv).mp ((hs_col_pivot zero).mpr al)))
  have test := hs_rectangle_single joint
  have nonflat : ¬ ∀ a, Aligned Q e a := by
    intro all
    rcases hs_orbit_axes zero test (all u) with row|⟨_,_,h,eu⟩
    · exact off (hs_col_blank (fun t q => zero t ((row t).mpr q)) v)
    exact off (total_aligned_flip ((h.1.2.2 eu v).mp (total_aligned_flip (all v))))
  have place {a : X} (ea : Aligned Q e a) (na : ¬ Origin Q a) :
      ∃ H J, sc_pair Q H J ∧ H e a := by
    obtain ⟨_,_,p,step⟩ := (hs_orbit_axes zero test ea).resolve_left
      (fun row => na (fun t q => zero t ((row t).mpr q)))
    exact ⟨_,_,hs_orbit_reflect sym zero nonflat test p,step⟩
  have loc : ∀ t, Q t e →
      ∃ a D, Bridge Q Q D ∧ D t a ∧ ∃ H J, sc_pair Q H J ∧ H e a := by
    intro t te
    obtain ⟨a,D,d,ta,ea⟩ := turn t te
    exact ⟨a,D,d,ta,place ea (fun z => (d.origin ta).mpr z e te)⟩
  have pos : ∃ a V, Bridge Q Q V ∧ V w a ∧ Aligned Q e a := by
    obtain ⟨r,re⟩ := g.2.1 e
    have tri := (g.2.2 ow ow re).mp ((hs_col_pivot zero).mpr (hs_col_blank zero r))
    rcases hs_col_read.mp tri with ⟨_,we,_⟩|⟨t,wt,_,et⟩
    · exact ⟨w,Eq,⟨fun a => ⟨a,rfl⟩,fun a => ⟨a,rfl⟩,
        by rintro _ _ _ _ rfl rfl; exact Iff.rfl⟩,rfl,total_aligned_flip we⟩
    obtain ⟨c,D,d,tc,_,_,p,ec⟩ := loc t (sym _ _ et)
    obtain ⟨b,wb⟩ := d.left w
    obtain ⟨a,V,h,ba,ea⟩ := lc_touch sym loc p ec ((d.edge wb tc).mp wt)
    exact ⟨a,_,bridge_chain d h,⟨b,wb,ba⟩,ea⟩
  obtain ⟨a,_,d,wa,ea⟩ := pos
  obtain ⟨_,_,p,pa⟩ := place ea (fun z => nw ((d.origin wa).mpr z))
  have act := hs_col_chain g (hs_col_chain (hs_focus_bridge d) (hs_col_flip (hs_focus_pair p)))
  have moved : ∃ H, hs_col_action Q H ∧ H o e := ⟨_,act,w,ow,a,wa,pa⟩
  obtain ⟨H,h,oe⟩ := moved
  exact ⟨hs_unit_transport sym zero nonflat turn joint h oe off,H,h,oe⟩

#print axioms hs_recenter_pair
#print axioms hs_recenter_contacts
#print axioms hs_recenter_event
#print axioms hs_recenter_move
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
