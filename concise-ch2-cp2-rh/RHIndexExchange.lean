import RHIndexSum

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop} {e o f a b t : X}
variable {ι κ : Type} {I : ι → Prop} {J : κ → Prop}
variable {H : (ι → X → Prop) → X → Prop} {G' : (κ → X → Prop) → X → Prop}
variable {u' v' : ι → X → Prop}

theorem index_zero (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H) :
    H (fun _ x => x = o) o :=
  sum (fun _ F => F (fun _ x => x = o) o) rfl
    (fun _ _ _ ih _ => ⟨o,o,ih,rfl,((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1⟩)

/-- Combine two witnessed sums entry by entry, preserving the supplied
    representative of their total. -/
theorem index_add (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (sum : IndexSum Q o I H) (left : H u' a) (right : H v' b)
    (add : IntrinsicSum Q a b t) :
    H (fun i z => ∃ x y, u' i x ∧ v' i y ∧ IntrinsicSum Q x y z) t := by
  refine sum (fun _ F => ∀ a b t, F u' a → F v' b → IntrinsicSum Q a b t →
    F (fun i z => ∃ x y, u' i x ∧ v' i y ∧ IntrinsicSum Q x y z) t) ?_ ?_ a b t left right add
  · intro x y z hx hy xy
    cases hx
    cases hy
    exact pin (rw_exact pin (am_null w))
      ((an_group w).single xy ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1)
  rintro S F i ih _ x y z ⟨p,q,hp,hq,pq⟩ ⟨r,s,hr,hs,rs⟩ xy
  obtain ⟨k,pr⟩ := (an_group w).reversible.toProbeSum.total p r
  obtain ⟨l,qs⟩ := (an_group w).reversible.toProbeSum.total q s
  exact ⟨k,l,ih p r k hp hr pr,⟨q,s,hq,hs,qs⟩,raq_medial w pq rs pr qs xy⟩

theorem index_exchange_forward (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (outer : IndexSum Q o I H) (inner : IndexSum Q o J G') {U : ι → κ → X → Prop}
    (rows : H (fun i => G' (U i)) t) : G' (fun j => H (fun i => U i j)) t := by
  refine outer (fun _ F => ∀ t, F (fun i => G' (U i)) t →
    G' (fun j => F (fun i => U i j)) t) ?_ ?_ t rows
  · intro x hx
    cases hx
    exact index_zero w inner
  rintro S F i ih _ x ⟨a,b,prev,row,ab⟩
  exact index_add w pin inner (ih a prev) row ab

/-- Finite exchange works for arbitrary relations. Each direction
    transports the witnesses of the input fold, including empty folds. -/
theorem index_exchange (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (outer : IndexSum Q o I H) (inner : IndexSum Q o J G') {U : ι → κ → X → Prop} :
    H (fun i => G' (U i)) t ↔ G' (fun j => H (fun i => U i j)) t :=
  ⟨index_exchange_forward (U:=U) w pin outer inner,
   index_exchange_forward (U:=fun j i => U i j) w pin inner outer⟩

#print axioms index_zero
#print axioms index_add
#print axioms index_exchange_forward
#print axioms index_exchange
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
