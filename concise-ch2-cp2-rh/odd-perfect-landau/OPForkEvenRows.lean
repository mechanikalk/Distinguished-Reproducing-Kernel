import OPForkCount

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

/-- Removing the same row from two products of the same family
    identifies the two counts independently of the removal order. -/
theorem op_fork_row_unique {S T : X → Prop} (w : rw_marked Q e o f M D P)
    (prod : OPRowProduct Q e o S i x) (rows : OPRowProduct Q e o T j y)
    (same : ∀ a, S a ↔ T a) : SameRow Q i j := by
  refine op_row_induct prod (fun U l _ => ∀ (W : X → Prop) j y,
    OPRowProduct Q e o W j y → (∀ a, U a ↔ W a) → SameRow Q l j) ?_ ?_ T j y rows same
  · intro U l _ empty lo _ W j y right both
    refine am_trans lo (am_rev ((hs_row_cases w j o).resolve_right ?_))
    intro nj
    obtain ⟨a,wa⟩ := op_crowd_row right nj
    exact empty a ((both a).mpr wa)
  intro U V a l k _ _ hit ha drop _ ih lk _ W j y right both
  obtain ⟨R,r,z,cut,tail,rj,_⟩ := op_row_strip w right ((both a).mp hit) ha
  have lr := ih R r z tail (by
    intro b
    refine (drop b).trans (Iff.trans ?_ (cut b).symm)
    exact ⟨fun h => ⟨(both b).mp h.1,h.2⟩,fun h => ⟨(both b).mpr h.1,h.2⟩⟩)
  exact (an_group w).single ((ag_rows w lr am_refl am_refl).mp lk) rj

theorem op_fork_row_move {S : X → Prop} (w : rw_marked Q e o f M D P)
    (prod : OPRowProduct Q e o S i x) (ij : SameRow Q i j) :
    OPRowProduct Q e o S j x := by
  refine op_row_induct prod (fun U l y => SameRow Q l j → OPRowProduct Q e o U j y) ?_ ?_ ij
  · intro U l y empty lo ye lj
    exact fun _ start _ => start U j y empty (am_trans (am_rev lj) lo) ye
  intro U V a l k _ _ hit ha drop rest _ lk ay kj
  exact op_row_push ha hit drop rest ((ag_rows w am_refl am_refl kj).mp lk) ay

/-- Keep exactly the rows divisible by the chosen count. -/
theorem op_fork_even_rows {S : X → Prop} (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (prod : OPRowProduct Q e o S i u) :
    ∃ j v, OPRowProduct Q e o (fun x => S x ∧ CountDvd Q e o d x) j v := by
  refine op_row_induct prod (fun U _ _ => ∀ T : X → Prop, (∀ b, T b ↔ U b ∧ CountDvd Q e o d b) →
    ∃ j v, OPRowProduct Q e o T j v) ?_ ?_ (fun x => S x ∧ CountDvd Q e o d x) (fun _ => Iff.rfl)
  · intro U _ _ empty _ _ T part
    exact ⟨o,e,fun _ start _ => start T o e (fun b h => empty b ((part b).mp h).1) am_refl am_refl⟩
  intro U V a _ _ _ _ hit ha drop _ ih _ _ T part
  rcases cd_decide w hd ha with da|miss
  · obtain ⟨j,v,rows⟩ := ih (fun b => V b ∧ CountDvd Q e o d b) (fun _ => Iff.rfl)
    obtain ⟨k,jk⟩ := (an_group w).reversible.toProbeSum.total j e
    obtain ⟨z,_,av⟩ := cd_mul w ha (op_row_counts w rows).2
    refine ⟨k,z,op_row_push ha ((part a).mpr ⟨hit,da⟩) ?_ rows jk av⟩
    intro b
    exact ⟨fun h => ⟨(part b).mpr ⟨((drop b).mp h.1).1,h.2⟩,((drop b).mp h.1).2⟩,
      fun h => ⟨(drop b).mpr ⟨((part b).mp h.1).1,h.2⟩,((part b).mp h.1).2⟩⟩
  apply ih T
  intro b
  refine (part b).trans ⟨fun h => ⟨(drop b).mpr ⟨h.1,fun ba => miss (cd_move w h.2 am_refl ba)⟩,h.2⟩,?_⟩
  exact fun h => ⟨((drop b).mp h.1).1,h.2⟩

#print axioms op_fork_row_unique
#print axioms op_fork_row_move
#print axioms op_fork_even_rows
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
