import FoldOrthogonal

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same)
open Release RayCycle RowsTurn Temperature Ordered PolarCode Positive ScriptSign

variable {X : Type} {Q : X → X → Prop} {e o : X}

/-- One nonblank input at which the reference pairs to zero and
    fails the unit test supplies both a transverse direction and an
    aligned contact. The pairing test uses only motions and contact. -/
theorem hs_fold_zero :
    hs_exact_exchange Q e o ↔
      (∀ x y, Q x y → Q y x) ∧ Origin Q o ∧
      (∃ f, f≠o ∧ ap_value Q e o e f o ∧ ¬ ap_value Q e o e f e) ∧
      (∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a) ∧
      (∀ a, Aligned Q e a → Origin Q a ∨ ∃ H J u, pmv_pair Q H J ∧ H e u ∧ H u a) ∧
      (∀ H J A B, pmv_pair Q H J → pmv_pair Q A B → ∀ x u y v z, (x=e ∨ x=o) →
        H x u → A u y → A x v → H v z → z=y) ∧
      ∃ G, hs_col_action Q G ∧ G o e := by
  constructor
  · intro full
    obtain ⟨s,b,away⟩ := hs_exact_local_iff.mp full
    obtain ⟨f,_,_,ne,read,_⟩ := hs_local_cross full
    have eo : e≠o := fun eq => away (eq.symm ▸ hs_col_blank s.2.1 b)
    have miss : ¬ ap_value Q e o e f e := fun p => eo (hs_local_unique s p read)
    exact ⟨s.1,s.2.1,⟨f,ne,read,miss⟩,s.2.2.2⟩
  rintro ⟨sym,zero,⟨f,ne,read,miss⟩,turn,root,swap,G,g,oe⟩
  have test := hs_rectangle_single (hs_exact_exchange_joint zero root swap).2
  have access (a : X) (ea : Aligned Q e a) := hs_orbit_axes zero test ea
  have pin := (hs_axis_product_laws zero access swap).1
  have live : ¬ Origin Q f := fun z => ne ((pin f).mp (hs_axis_zero z))
  have away : ¬ Aligned Q e f := by
    intro ef
    obtain ⟨H,J,h,hf⟩ := (access f ef).resolve_left
      (fun row => live (fun t ft => zero t ((row t).mpr ft)))
    apply miss
    refine ⟨am_unit,?_⟩
    intro t z m
    refine ⟨fun ez => (zero t ((read.2 m).mp ez)).elim,?_⟩
    intro et
    have axis : Aligned Q e t := by
      rcases m with ⟨to',_⟩|⟨_,_,p,ht,_⟩
      · exact am_along (hs_axis_zero zero e) (am_rev to')
      exact (p.1.2.2 ht e).mp am_unit
    obtain ⟨c,ct⟩ := h.1.2.1 t
    have ec := (h.1.2.2 ct e).mpr axis
    obtain ⟨_,_,left,right⟩ := (hs_axis_product_iff zero).mp ⟨access,swap⟩ f c ef ec
    have n := (right t).mpr ((left t).mp (.inr ⟨H,J,h,hf,ct⟩))
    exact (zero c ((read.2 n).mp et)).elim
  have focus : hs_focus Q e o :=
    ⟨sym,zero,fun {_} => access _,turn,G,e,f,g,oe,away⟩
  have quiet : sx_quiet Q f e := by
    intro t ft et
    obtain ⟨H,J,p,ht⟩ := hs_focus_orbit focus live
      (fun z => z e (sym _ _ et)) (rw_align ft)
    obtain ⟨u,eu⟩ := p.1.1 e
    exact zero u ((read.2 (am_of p eu ht)).mp et)
  exact hs_exact_quiet_iff.mpr ⟨sym,zero,⟨f,away,quiet⟩,turn,root,swap,G,g,oe⟩

/-- Equivalently the exact zero response occurs at two distinct
    inputs. Neither input needs to be identified in advance as live. -/
theorem hs_fold_zero_pair :
    hs_exact_exchange Q e o ↔
      (∀ x y, Q x y → Q y x) ∧ Origin Q o ∧
      (∃ x y, x≠y ∧ ∀ a, (ap_value Q e o e x a ↔ a=o) ∧ (ap_value Q e o e y a ↔ a=o)) ∧
      (∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a) ∧
      (∀ a, Aligned Q e a → Origin Q a ∨ ∃ H J u, pmv_pair Q H J ∧ H e u ∧ H u a) ∧
      (∀ H J A B, pmv_pair Q H J → pmv_pair Q A B → ∀ x u y v z, (x=e ∨ x=o) →
        H x u → A u y → A x v → H v z → z=y) ∧
      ∃ G, hs_col_action Q G ∧ G o e := by
  constructor
  · intro full
    have s := (hs_exact_local_iff.mp full).1
    obtain ⟨f,_,_,ne,p,_⟩ := hs_local_cross full
    obtain ⟨b,_,read⟩ := hs_local_adjoint s (hs_axis_zero s.2.1 e)
    have ob := (read o).1.mp am_star_zero
    subst b
    exact ⟨s.1,s.2.1,⟨f,o,ne,fun a =>
      ⟨⟨fun q => hs_local_unique s q p,fun eq => eq.symm ▸ p⟩,(read a).2.2⟩⟩,s.2.2.2⟩
  rintro ⟨sym,zero,⟨x,y,ne,read⟩,turn,root,swap,G,g,oe⟩
  have test := hs_rectangle_single (hs_exact_exchange_joint zero root swap).2
  have access (a : X) (ea : Aligned Q e a) := hs_orbit_axes zero test ea
  have pin := (hs_axis_product_laws zero access swap).1
  have off : ¬ ∀ t, Aligned Q e t := by
    intro all
    have collapse := (hs_axis_direction zero pin access).mp all
    exact ne ((collapse x).trans (collapse y).symm)
  have eo : e≠o := fun eq => off (eq.symm ▸ hs_col_blank zero)
  have decide : x=o ∨ x≠o := by
    obtain ⟨v,vx⟩ := g.2.1 x
    have fan := (g.2.2 oe oe vx).mp ((hs_col_pivot zero).mpr (hs_col_blank zero v))
    rcases hs_col_read.mp fan with ⟨_,ex,_⟩|⟨t,_,_,xt⟩
    · rcases access x ex with row|⟨_,_,h,hx⟩
      · exact .inl ((pin x).mp (hs_axis_zero (Q := Q) (o := x)
          (fun t hit => zero t ((row t).mpr hit))))
      exact .inr (fun xo => eo ((pin e).mp fun k => (h.1.2.2 hx k).mpr ((pin x).mpr xo k)))
    exact .inr (fun xo => zero t (xo ▸ xt))
  refine hs_fold_zero.mpr ⟨sym,zero,?_,turn,root,swap,G,g,oe⟩
  rcases decide with xo|nx
  · exact ⟨y,fun yo => ne (xo.trans yo.symm),(read o).2.mpr rfl,fun p => eo ((read e).2.mp p)⟩
  exact ⟨x,nx,(read o).1.mpr rfl,fun p => eo ((read e).1.mp p)⟩

#print axioms hs_fold_zero
#print axioms hs_fold_zero_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
