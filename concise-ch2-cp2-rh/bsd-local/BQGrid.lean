import BQCell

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


/-- The positive steps through p² and the pairs of rows below p
    determine one another, in both directions up to SameRow. -/
def BQGrid (Q : X → X → Prop) (e o p m : X) : Prop :=
  (∀ t, rc_count Q e o t → ¬ SameRow Q t o → Within Q e o t m →
    ∃ x y, rc_count Q e o x ∧ rc_count Q e o y ∧ Smaller Q e o x p ∧
      Smaller Q e o y p ∧ BQCell Q e o p t x y ∧
      ∀ s u v, SameRow Q t s → BQCell Q e o p s u v → SameRow Q x u ∧ SameRow Q y v) ∧
  (∀ x y, rc_count Q e o x → rc_count Q e o y → Smaller Q e o x p → Smaller Q e o y p →
    ∃ t, rc_count Q e o t ∧ ¬ SameRow Q t o ∧ Within Q e o t m ∧ BQCell Q e o p t x y ∧
      ∀ s u v, SameRow Q x u → SameRow Q y v → BQCell Q e o p s u v → SameRow Q t s)

theorem bq_grid (w : rw_marked Q e o f M D P) (hp : rc_count Q e o p)
    (np : ¬ SameRow Q p o) (pp : am_mul Q e o p p m) :
    BQGrid Q e o p m := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  constructor
  · intro t ht nt tm
    obtain ⟨l,hl,le⟩ := (rc_cases ht).resolve_left nt
    obtain ⟨y,x,div⟩ := residue_exists w hl hp np
    have cell : BQCell Q e o p t x y := ⟨l,le,div⟩
    obtain ⟨hy,hx,xp,r,py,rx⟩ := div
    have lt : Smaller Q e o l t := ⟨e,count_one w,am_one_live w,le⟩
    have rm := bh_then w ⟨x,hx,rx⟩ (bh_up w lt tm)
    exact ⟨x,y,hx,hy,xp,smaller_cancel w hy hp hp py pp rm,cell,
      fun _ _ _ ts other => bq_cell_unique w hp cell other ts⟩
  intro x y hx hy xp yp
  obtain ⟨r,hr,py⟩ := cd_mul w hp hy
  obtain ⟨l,rx⟩ := plus r x
  obtain ⟨t,le⟩ := plus l e
  have hl := count_add w hr hx rx
  refine ⟨t,rc_succ hl le,roc_live w hl le,?_,⟨l,le,hy,hx,xp,r,py,rx⟩,?_⟩
  · obtain ⟨a,ha,na,xa⟩ := xp
    obtain ⟨b,hb,nb,yb⟩ := yp
    obtain ⟨c,hc,ce⟩ := (rc_cases ha).resolve_left na
    obtain ⟨d,hd,de⟩ := (rc_cases hb).resolve_left nb
    obtain ⟨k,hk,pd⟩ := cd_mul w hp hd
    obtain ⟨v,_,pb⟩ := cd_mul w hp hb
    obtain ⟨u,rp⟩ := plus r p
    have uk := defect_assoc w rp
      (ag_distrib w (an_swap w de) (am_one_right w (cd_axis w hp)) pd pb)
      (ag_distrib w yb py pb pp)
    have la := defect_assoc w rx xa rp
    have tc := defect_assoc w le (an_swap w ce) la
    exact within_trans w ⟨c,hc,tc⟩ ⟨k,hk,uk⟩
  rintro s u v xu yv ⟨b,be,_,_,_,d,pv,du⟩
  have rd := am_congr w py pv am_refl yv
  have lb := grp.single ((ag_rows w rd xu am_refl).mp rx) du
  exact grp.single ((ag_rows w lb am_refl am_refl).mp le) be

#print axioms BQGrid
#print axioms bq_grid
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
