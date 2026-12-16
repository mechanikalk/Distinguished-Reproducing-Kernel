import SignedUnitDepth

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

/-- If every point is on the unit direction, adding the proposed
    image o ↦ e preserves every positive contact and every old
    comparison of directions, with all columns held fixed. -/
theorem hs_unit_change (zero : Origin Q o) (flat : ∀ z, Aligned Q e z) :
    ∃ H, pmv_pair Q H Eq ∧ H o e ∧ (∀ x, H x x) := by
  let H (x y : X) := x = y ∨ (x = o ∧ y = e)
  have trial : pmv_pair Q H Eq := by
    refine ⟨⟨fun x => ⟨x,.inl rfl⟩,fun y => ⟨y,.inl rfl⟩,?_⟩,
      ⟨fun x => ⟨x,rfl⟩,fun y => ⟨y,rfl⟩,?_⟩,?_⟩
    · rintro _ _ (rfl|⟨rfl,rfl⟩) k
      · exact Iff.rfl
      exact ⟨fun _ => total_aligned_flip (flat k),fun _ =>
        total_aligned_flip (hs_col_blank zero k)⟩
    · rintro _ _ rfl _
      exact Iff.rfl
    rintro _ _ _ _ (rfl|⟨rfl,rfl⟩) rfl hit
    · exact hit
    exact (zero _ hit).elim
  exact ⟨H,trial,.inr ⟨rfl,rfl⟩,fun _ => .inl rfl⟩

/-- Transport evidence from anywhere in the table to the unit.
    In particular, a proposed fourth cut provides its own evidence.
    We do not convert a negated universal into an existential. -/
theorem hs_unit_transport (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (nonflat : ¬ ∀ z, Aligned Q e z)
    (turn : ∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a)
    (joint : hs_rectangle Q e) (g : hs_col_action Q G) (oe : G o e)
    (apart : ¬ Aligned Q x y) : hs_focus Q e o := by
  have test := hs_rectangle_single joint
  have place {u : X} (eu : Aligned Q e u) (nu : ¬ Origin Q u) :
      ∃ H J, sc_pair Q H J ∧ H e u := by
    rcases hs_orbit_axes zero test eu with row|⟨H,J,h,move⟩
    · exact (nu (fun t q => zero t ((row t).mpr q))).elim
    exact ⟨H,J,hs_orbit_reflect sym zero nonflat test h,move⟩
  have loc : ∀ t, Q t e →
      ∃ c D, Bridge Q Q D ∧ D t c ∧ ∃ H J, sc_pair Q H J ∧ H e c := by
    intro t te
    obtain ⟨c,D,d,tc,ec⟩ := turn t te
    exact ⟨c,D,d,tc,place ec (fun z => (d.origin tc).mpr z e te)⟩
  have pos : ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a := by
    obtain ⟨v,vx⟩ := g.2.1 x
    have tri := (g.2.2 oe oe vx).mp ((hs_col_pivot zero).mpr (hs_col_blank zero v))
    rcases hs_col_read.mp tri with ⟨_,ex,_⟩|⟨t,et,_,xt⟩
    · exact ⟨x,Eq,⟨fun a => ⟨a,rfl⟩,fun a => ⟨a,rfl⟩,
        by rintro _ _ _ _ rfl rfl; exact Iff.rfl⟩,rfl,ex⟩
    obtain ⟨c,D,d,tc,_,_,p,ec⟩ := loc t (sym _ _ et)
    obtain ⟨b,xb⟩ := d.left x
    obtain ⟨a,V,h,ba,ea⟩ := lc_touch sym loc p ec ((d.edge xb tc).mp xt)
    exact ⟨a,_,bridge_chain d h,⟨b,xb,ba⟩,ea⟩
  obtain ⟨a,V,d,xa,ea⟩ := pos
  obtain ⟨b,yb⟩ := d.left y
  obtain ⟨_,_,p,move⟩ := place ea (fun z => apart (hs_col_blank ((d.origin xa).mpr z) y))
  exact ⟨sym,zero,fun al => hs_orbit_axes zero test al,turn,G,e,b,g,oe,fun eb =>
    apart ((ir_aligned d xa yb).mpr
      (total_aligned_flip ((p.1.2.2 move b).mp (total_aligned_flip eb))))⟩

/-- The exclusion needs no witness of nonalignment. The supposed
    fourth cut supplies that witness inside the contradiction. -/
theorem hs_unit_bound (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (nonflat : ¬ ∀ z, Aligned Q e z)
    (turn : ∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a)
    (joint : hs_rectangle Q e) (g : hs_col_action Q G) (oe : G o e) :
    (¬ ∀ z, Aligned Q e z) ∧
    ∀ A B C D E, rd_cut Q A B → rd_cut Q B C → rd_cut Q C D → rd_cut Q D E → False := by
  refine ⟨nonflat,?_⟩
  intro A B C D E p q r t
  have witness : ∃ a b, ¬ Aligned Q a b := by
    obtain ⟨a,_,_,_,i⟩ := p
    obtain ⟨b,u,iu,bu,j⟩ := q
    obtain ⟨_,v,jv,_⟩ := r
    obtain ⟨iv,bv⟩ := (j v).mp jv
    exact ⟨a,b,fun ab => bu ((ge_touch ab ((i v).mp iv).2 bv u).mp ((i u).mp iu).2)⟩
  obtain ⟨a,b,off⟩ := witness
  exact hs_focus_cuts (hs_unit_transport sym zero nonflat turn joint g oe off) p q r t

#print axioms hs_unit_change
#print axioms hs_unit_transport
#print axioms hs_unit_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
