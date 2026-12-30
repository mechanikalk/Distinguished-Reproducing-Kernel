import OPStairLimit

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

variable {S A : X → Prop}

/-- Insert a fresh row in a product of admissible rows. The
    predicate keeps only admissible representatives of the new row. -/
theorem op_crowd_insert (prod : OPRowProduct Q e o S i u)
    (hp : rc_count Q e o p) (hit : A p) (keep : ∀ r, S r → A r ∧ ¬ SameRow Q r p)
    (ij : IntrinsicSum Q i e j) (pu : am_mul Q e o p u v) :
    ∃ R, OPRowProduct Q e o R j v ∧ ∀ r, R r → A r := by
  refine ⟨fun r => S r ∨ (SameRow Q r p ∧ A r),op_row_push hp (.inr ⟨am_refl,hit⟩) ?_
    prod ij pu,fun r h => h.elim (fun sr => (keep r sr).1) (fun h => h.2)⟩
  intro r
  refine ⟨fun sr => ⟨.inl sr,(keep r sr).2⟩,?_⟩
  rintro ⟨sr|⟨rp,_⟩,diff⟩
  · exact sr
  exact (diff rp).elim

/-- Any smaller prescribed number of rows can be retained. -/
theorem op_crowd_trim (w : rw_marked Q e o f M D P) (hm : rc_count Q e o m)
    (prod : OPRowProduct Q e o S i u) (mi : Within Q e o m i) :
    ∃ R v, OPRowProduct Q e o R m v ∧ ∀ r, R r → S r := by
  refine op_row_induct prod (fun U j _ => Within Q e o m j →
    ∃ R v, OPRowProduct Q e o R m v ∧ ∀ r, R r → U r) ?_ ?_ mi
  · rintro U j _ empty jo _ ⟨g,hg,mg⟩
    have mo := (ro_proper w (roc_nonnegative w hm) (roc_nonnegative w hg)
      ((ag_rows w am_refl am_refl jo).mp mg)).1
    exact ⟨U,e,fun R start _ => start _ _ _ empty mo am_refl,fun _ h => h⟩
  intro U V a i j x z hit ha drop rest ih ij ax mj
  rcases odd_upper w ij mj with mi|eq
  · obtain ⟨R,v,part,sub⟩ := ih mi
    exact ⟨R,v,part,fun r h => ((drop r).mp (sub r h)).1⟩
  exact ⟨U,z,op_row_push ha hit drop rest ((ag_rows w am_refl am_refl (am_rev eq)).mp ij) ax,
    fun _ h => h⟩

/-- A nonempty product has a marked row without requiring
    a decision procedure for its membership predicate. -/
theorem op_crowd_row (prod : OPRowProduct Q e o S i u) (ni : ¬ SameRow Q i o) : ∃ p, S p := by
  refine prod (fun U j _ => (¬ SameRow Q j o) → ∃ p, U p) ?_ ?_ ni
  · exact fun _ _ _ _ jo _ nj => (nj jo).elim
  exact fun _ _ a _ _ _ _ hit _ _ _ _ _ _ => ⟨a,hit⟩

#print axioms op_crowd_insert
#print axioms op_crowd_trim
#print axioms op_crowd_row
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
