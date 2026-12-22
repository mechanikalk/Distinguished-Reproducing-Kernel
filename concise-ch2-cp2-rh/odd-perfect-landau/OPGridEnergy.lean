import OPGridInsert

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

/-- Sum the square comparison over the labels. Each load contributes
    itself and its ordered pairs of different visits to its square. -/
theorem op_grid_energy (w : rw_marked Q e o f M D P) {H : X → X → Prop}
    (read : OPGridBins Q e o H b n s) (hc : rc_count Q e o c) (cc : am_mul Q e o c c d)
    (cn : am_mul Q e o c n x) (tw : IntrinsicSum Q x x y) (ns : IntrinsicSum Q n s t)
    (db : am_mul Q e o d b u) (tu : IntrinsicSum Q t u v) : Within Q e o y v := by
  have plus := (an_group w).reversible.toProbeSum.total
  have hd := count_mul w hc hc cc
  refine (read (fun b n s => OPGridBins Q e o H b n s ∧
    ∀ x y t u v, am_mul Q e o c n x → IntrinsicSum Q x x y → IntrinsicSum Q n s t →
      am_mul Q e o d b u → IntrinsicSum Q t u v → Within Q e o y v) ?_ ?_).2 x y t u v cn tw ns db tu
  · intro i j k io jo ko
    refine ⟨fun _ start _ => start _ _ _ io jo ko,?_⟩
    intro x y t u v cj tw jk di tu
    have xo := (am_zero w cj).mpr (.inr jo)
    have yo := am_trans (am_rev ((rc_add_zero w xo).mp tw)) xo
    have ht := count_add w (rc_null jo) (rc_null ko) jk
    have hv := count_add w ht (count_mul w hd (rc_null io) di) tu
    exact ⟨v,hv,an_swap w ((rc_add_zero w yo).mpr am_refl)⟩
  intro i j k b m s a g h old ib hit ha hg aa ag ja kg
  refine ⟨op_grid_push old.1 ib hit ha hg aa ag ja kg,?_⟩
  intro x y t u v cm tw ms db tu
  obtain ⟨hi,hj,_⟩ := op_grid_counts w old.1
  obtain ⟨p,_,cj⟩ := cd_mul w hc hj
  obtain ⟨q,_,ca⟩ := cd_mul w hc ha
  obtain ⟨r,pr⟩ := plus p p
  obtain ⟨l,ql⟩ := plus q q
  have pq := ag_distrib w ja cj ca cm
  have rl := op_grid_add w pq pq tw pr ql
  obtain ⟨n,jk⟩ := plus j k
  obtain ⟨z,_,di⟩ := cd_mul w hd hi
  have nh := op_grid_add w ja kg ms jk ag
  have zd := ag_distrib w ib di (am_one_right w (cd_axis w hd)) db
  obtain ⟨total,nz⟩ := plus n z
  obtain ⟨weight,sq⟩ := plus h d
  have prev := old.2 p r n z total cj pr jk di nz
  have next := op_grid_square w ha hc aa cc (aq_comm w ca (cd_axis w ha)) ql sq
  exact op_limit_add w prev next rl (op_grid_add w nh zd tu nz sq)

#print axioms op_grid_energy
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
