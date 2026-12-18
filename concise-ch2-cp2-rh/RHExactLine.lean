import RHPolarSelection
import RHFrameOrbit
import RHCasimir

set_option autoImplicit false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

/-- A single diagonal on either face detects exactly when a symmetry
    of the two tables takes s to its unit reflection y = 1 - s*. -/
theorem exact_line {X : Type} {Q : X → X → Prop}
    (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ K L, rax_solution Q e K L ∧
    let result := ∃ o, Origin Q o ∧
      (∀ s, Aligned Q e s → ∃ a y, am_star Q e o s a ∧ IntrinsicSum Q a y e) ∧
      ∀ s a y, am_star Q e o s a → IntrinsicSum Q a y e →
        ((∃ z, K s s z ∧ K y y z) ↔ Critical Q e o s) ∧
        ((∃ z, L s s z ∧ L y y z) ↔ Critical Q e o s) ∧
        ((∃ R, TableAction K R ∧ TableAction L R ∧ R s y) ↔ Critical Q e o s) ∧
        (SameRow Q s y ↔ Critical Q e o s)
    result ∧ hs_member K L result := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨pair,_⟩ := all e ee
  refine ⟨_,_,pair,?_⟩
  intro result
  suffices out : result from ⟨out,(hs_member_rule pair _).mp out⟩
  obtain ⟨o,_,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp pair)
  have g := an_group w
  refine ⟨o,ra_origin w,?_,?_⟩
  · intro s rs
    obtain ⟨a,_,sa,_⟩ := am_star_total w rs
    obtain ⟨y,ay⟩ := g.reversible.onto a e
    exact ⟨a,y,sa,ay⟩
  intro s a y sa ay
  have rs := am_star_axis w sa
  have ry := az_diff_axis w (am_star_axis w (am_star_rev w sa)) am_unit ay
  obtain ⟨b,_,yb,_⟩ := am_star_total w ry
  have sb := conjugate_split w ay (am_star_rev w sa) yb
  obtain ⟨m,sm,_⟩ := am_total w rs a
  obtain ⟨n,yn,_⟩ := am_total w ry b
  obtain ⟨h,sy,_⟩ := am_total w rs y
  -- Adding the same product sy to the two norms returns s and y.
  have hm := an_swap w (ag_distrib w ay sm sy (am_one_right w rs))
  have hn := ag_distrib w sb (aq_comm w sy ry) yn (am_one_right w ry)
  have ss := hs_pair_product w (am_star_rev w sa) sm
  have yy := hs_pair_product w (am_star_rev w yb) yn
  have fixed : SameRow Q s y ↔ Critical Q e o s :=
    ⟨fun eq => ⟨a,sa,an_swap w ((ag_rows w am_refl eq am_refl).mpr ay)⟩,
     fun line => g.cancel (an_swap w ((line_at w sa).mp line)) ay am_refl⟩
  have diag : ap_value Q e o y y m ↔ Critical Q e o s :=
    ⟨fun yym => fixed.mp (g.single hm
      ((ag_rows w am_refl (ap_unique w yy yym) am_refl).mp hn)),
     fun line => ap_compat w ss (fixed.mpr line) (fixed.mpr line) am_refl⟩
  obtain ⟨either,orbit,_⟩ := shell_orbit (y := y) w k l ss
  refine ⟨⟨fun hit => diag.mp (either.mp (.inl hit)),?_⟩,
    ⟨fun hit => diag.mp (either.mp (.inr hit)),?_⟩,orbit.symm.trans diag,fixed⟩
  · intro line
    obtain ⟨z,read,_⟩ := (ac_total w s s).1
    have hit := (k s s z).mpr read
    obtain ⟨_,act,_,move⟩ := orbit.mp (diag.mpr line)
    exact ⟨z,hit,(act.compares move move z).mp hit⟩
  intro line
  obtain ⟨z,read,_⟩ := (ac_total w s s).2
  have hit := (l s s z).mpr read
  obtain ⟨_,_,act,move⟩ := orbit.mp (diag.mpr line)
  exact ⟨z,hit,(act.compares move move z).mp hit⟩

#print axioms exact_line
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
