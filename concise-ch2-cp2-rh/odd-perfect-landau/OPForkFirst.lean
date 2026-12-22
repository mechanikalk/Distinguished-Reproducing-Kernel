import OPForkRare

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}


/-- A nonempty product of count rows has a least row. The
    order comparison is performed on the actual representatives. -/
theorem op_fork_first {S : X → Prop} (w : rw_marked Q e o f M D P)
    (prod : OPRowProduct Q e o S i v) (all : ∀ a, S a → rc_count Q e o a)
    (ni : ¬ SameRow Q i o) :
    ∃ x, S x ∧ ∀ y, S y → Within Q e o x y := by
  refine op_row_induct prod (fun U j _ => (∀ a, U a → rc_count Q e o a) → (¬ SameRow Q j o) →
    ∃ x, U x ∧ ∀ y, U y → Within Q e o x y) ?_ ?_ all ni
  · exact fun _ _ _ _ jo _ _ nj => (nj jo).elim
  intro U V p j k x z up hp drop rest ih _ _ counts _
  have same : ∀ y, SameRow Q y p → Within Q e o p y :=
    fun _ yp => ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev yp)⟩
  rcases hs_row_cases w j o with jo|nj
  · refine ⟨p,up,?_⟩
    intro y uy
    rcases hs_row_cases w y p with yp|ne
    · exact same y yp
    have empty : ∀ a, ¬ V a := by
      refine op_row_induct rest (fun W l _ => SameRow Q l o → ∀ a, ¬ W a) ?_ ?_ jo
      · exact fun _ _ _ none _ _ _ => none
      intro W Z a l r _ _ _ _ _ rows _ le _ ro
      exact (roc_live w (op_row_counts w rows).1 le ro).elim
    exact (empty y ((drop y).mpr ⟨uy,ne⟩)).elim
  obtain ⟨a,va,low⟩ := ih (fun a va => counts a ((drop a).mp va).1) nj
  have ha := counts a ((drop a).mp va).1
  rcases op_bound w hp ha with pa|ap
  · refine ⟨p,up,?_⟩
    intro y uy
    rcases hs_row_cases w y p with yp|ne
    · exact same y yp
    exact within_trans w pa (low y ((drop y).mpr ⟨uy,ne⟩))
  obtain ⟨g,hg,_,ag⟩ := ap
  refine ⟨a,((drop a).mp va).1,?_⟩
  intro y uy
  rcases hs_row_cases w y p with yp|ne
  · exact ⟨g,hg,(ag_rows w am_refl am_refl (am_rev yp)).mp ag⟩
  exact low y ((drop y).mpr ⟨uy,ne⟩)

#print axioms op_fork_first
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
