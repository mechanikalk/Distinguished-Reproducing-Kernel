import RHPrimeVia
import RHBalance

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

/-- The sum of the two diagonal entries of the two-step transfer.
    In scalar notation this is (n+z)(m+z) + z + (1+z). -/
def PairTrace (Q : X → X → Prop) (e o n m z t : X) : Prop :=
  ∃ x y c d l, IntrinsicSum Q n z x ∧ IntrinsicSum Q m z y ∧
    am_mul Q e o x y c ∧ IntrinsicSum Q e z d ∧ IntrinsicSum Q c z l ∧ IntrinsicSum Q l d t

theorem trace_value (w : rw_marked Q e o f M D P) (h : PairTrace Q e o n m z t)
    (nx : IntrinsicSum Q n z x) (my : IntrinsicSum Q m z y)
    (xy : am_mul Q e o x y c) (ez : IntrinsicSum Q e z d) (cz : IntrinsicSum Q c z l) :
    IntrinsicSum Q l d t := by
  obtain ⟨_,_,_,_,_,nu,mv,uv,ed,az,bd⟩ := h
  have eq := am_congr w uv xy ((an_group w).single nu nx) ((an_group w).single mv my)
  have bl := (an_group w).single ((ag_rows w eq am_refl am_refl).mp az) cz
  exact (ag_rows w bl ((an_group w).single ed ez) am_refl).mp bd

theorem trace_products (w : rw_marked Q e o f M D P)
    (h : PairTrace Q e o n m z t) (k : PairTrace Q e o a b z t)
    (nx : IntrinsicSum Q n z x) (my : IntrinsicSum Q m z y)
    (ap : IntrinsicSum Q a z p) (bq : IntrinsicSum Q b z q)
    (xy : am_mul Q e o x y c) : am_mul Q e o p q c := by
  obtain ⟨_,_,r,d,_,au,bv,uv,ez,_⟩ := id k
  have group := an_group w
  have plus := group.reversible.toProbeSum.total
  have pq := am_move w uv (group.single au ap) (group.single bv bq) am_refl
  obtain ⟨_,cz⟩ := plus c z
  obtain ⟨_,lz⟩ := plus r z
  have left := trace_value w h nx my xy ez cz
  have right := trace_value w k ap bq pq ez lz
  have eq := group.cancel (an_swap w right) (an_swap w left) am_refl
  exact am_move w pq am_refl am_refl (group.cancel (an_swap w lz) (an_swap w cz) eq)

theorem trace_swap (w : rw_marked Q e o f M D P) (rm : Aligned Q e m) (rz : Aligned Q e z)
    (h : PairTrace Q e o n m z t) : PairTrace Q e o m n z t := by
  obtain ⟨x,y,c,d,l,nx,my,xy,ez,cz,ld⟩ := h
  exact ⟨y,x,c,d,l,my,nx,aq_comm w xy (an_sum_axis w rm rz my),ez,cz,ld⟩

theorem trace_total (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (rn : Aligned Q e n) (rm : Aligned Q e m) (rz : Aligned Q e z) :
    ∃ t, Aligned Q e t ∧ ∀ a, PairTrace Q e o n m z a ↔ a=t := by
  obtain ⟨x,rx,nx,_⟩ := ah_sum w rn rz
  obtain ⟨y,ry,my,_⟩ := ah_sum w rm rz
  obtain ⟨c,xy,_⟩ := am_total w rx y
  obtain ⟨d,rd,ez,_⟩ := ah_sum w am_unit rz
  obtain ⟨l,rl,cz,_⟩ := ah_sum w (am_closed w xy ry) rz
  obtain ⟨t,rt,ld,_⟩ := ah_sum w rl rd
  refine ⟨t,rt,fun a => ⟨fun h => pin (rw_exact pin rt)
    ((an_group w).single (trace_value w h nx my xy ez cz) ld),?_⟩⟩
  rintro rfl
  exact ⟨x,y,c,d,l,nx,my,xy,ez,cz,ld⟩

/-- The contribution beyond the trace equals the last prime norm. -/
theorem trace_offset (w : rw_marked Q e o f M D P)
    (mz : IntrinsicSum Q m z b) (cb : IntrinsicSum Q c b k) (kd : IntrinsicSum Q k d y)
    (cz : IntrinsicSum Q c z l) (ld : IntrinsicSum Q l d t) : IntrinsicSum Q t m y := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have lm := raq_medial w (zero c).2 (an_swap w mz) cz (zero m).1 cb
  exact raq_medial w lm (zero d).2 ld (zero m).2 kd

theorem norm_aligned (w : rw_marked Q e o f M D P) (pn : NormAt Q e o p n) :
    Aligned Q e n := by
  obtain ⟨_,pt,prod⟩ := pn
  exact am_closed w prod (am_star_axis w (am_star_rev w pt))

#print axioms trace_value
#print axioms trace_products
#print axioms trace_swap
#print axioms trace_total
#print axioms trace_offset
#print axioms norm_aligned
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
