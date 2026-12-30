import RHWeakBoundary
import RHAdjoint

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}

variable {A B C E G H I J N U V W Y Z : X}

variable {B₁ B₂ B₃ : X → X → X → Prop}
variable {ξ η μ ν α β γ δ : X}

/-- The edge is the graph of multiplication by p on the marks. Take
    the discrepancy from its adjoint on the trial and test values.
    Neither a flux nor a value at the following edge is specified. -/
def WeakEdge (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (d p x y ξ η t : X) : Prop :=
  ∃ r u v a b, am_star Q e o p r ∧ am_mul Q e o r x u ∧ am_mul Q e o r ξ v ∧
    IntrinsicSum Q u a y ∧ IntrinsicSum Q v b η ∧ GraphPair Q e o K L d a x b ξ t

theorem weak_edge_tests (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (dd : am_mul Q e o d d z) (rp : Aligned Q e p) (x y : X) :
    WeakEdge Q e o K L d p x y o o o ∧ ∀ ξ η, ∃ t, WeakEdge Q e o K L d p x y ξ η t := by
  have grp := an_group w
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  have rz := am_closed w dd (ad_axis w dd)
  obtain ⟨r,rr,pr,_⟩ := am_star_total w rp
  obtain ⟨u,rx,_⟩ := am_total w rr x
  obtain ⟨a,ua⟩ := grp.reversible.onto u y
  refine ⟨⟨r,u,o,a,o,pr,rx,am_zero_right w rr,ua,(zero o).1,
    (graph_pair_iff w k' l' dd (weak_zero w a) (weak_zero w x) (am_zero_right w rz)).mpr
      (zero o).1⟩,?_⟩
  intro ξ η
  obtain ⟨v,rv,_⟩ := am_total w rr ξ
  obtain ⟨b,vb⟩ := grp.reversible.onto v η
  obtain ⟨m,ab,_⟩ := ap_total w a b
  obtain ⟨n,xξ,_⟩ := ap_total w x ξ
  obtain ⟨s,zn,_⟩ := am_total w rz n
  obtain ⟨t,ms⟩ := grp.reversible.toProbeSum.total m s
  exact ⟨t,r,u,v,a,b,pr,rx,rv,ua,vb,(graph_pair_iff w k' l' dd ab xξ zn).mpr ms⟩

/-- The edge comparison telescopes to the end readings. -/
theorem weak_edge_read (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (dd : am_mul Q e o d d z) (pr : am_star Q e o p r)
    (rx : am_mul Q e o r x u) (uj : IntrinsicSum Q u j y)
    (zx : am_mul Q e o z x a) (pj : am_mul Q e o p j b) (ha : IntrinsicSum Q h a b) :
    BoundaryRead Q e o (WeakEdge Q e o K L d p x y) h j := by
  rintro ξ η t ⟨r',u',v,J,V,pr',rx',rv,uj',vv,entry⟩
  have rr := am_star_congr w pr' pr am_refl
  have jj := (an_group w).cancel
    ((ag_rows w (am_congr w rx' rx rr am_refl) am_refl am_refl).mp uj') uj am_refl
  obtain ⟨m,JV,_⟩ := ap_total w J V
  obtain ⟨n,xξ,_⟩ := ap_total w x ξ
  obtain ⟨s,zn,_⟩ := am_total w (ad_axis w zx) n
  have ms := (graph_pair_iff w k' l' dd JV xξ zn).mp entry
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨A,hξ,_⟩ := ap_total w h ξ
  obtain ⟨B,As⟩ := plus A s
  obtain ⟨C,Bm⟩ := plus B m
  have bξ := ap_add w hξ (ap_linear w xξ zx zn) ha As
  have jv := (adjoint_pairing w pr pj (am_move w rv rr am_refl am_refl)).mp bξ
  exact ⟨A,C,hξ,ah_add_right w jv (ap_compat w JV jj am_refl am_refl) vv Bm,
    az_rotate w As (an_swap w ms) Bm⟩

/-- Every fixed trial edge has boundary readings. -/
theorem weak_edge_boundary (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (dd : am_mul Q e o d d z) (rp : Aligned Q e p)
    (ax : Aligned Q e x) (ay : Aligned Q e y) :
    ∃ h j, Aligned Q e h ∧ Aligned Q e j ∧ BoundaryRead Q e o (WeakEdge Q e o K L d p x y) h j := by
  have grp := an_group w
  obtain ⟨r,rr,pr,_⟩ := am_star_total w rp
  obtain ⟨u,rx,_⟩ := am_total w rr x
  obtain ⟨j,uj⟩ := grp.reversible.onto u y
  have rj := az_diff_axis w (am_closed w rx ax) ay uj
  obtain ⟨a,zx,_⟩ := am_total w (am_closed w dd (ad_axis w dd)) x
  obtain ⟨b,pj,_⟩ := am_total w rp j
  obtain ⟨h,ah⟩ := grp.reversible.onto a b
  exact ⟨h,j,az_diff_axis w (am_closed w zx ax) (am_closed w pj rj) ah,rj,
    weak_edge_read w k' l' dd pr rx uj zx pj (an_swap w ah)⟩

/-- Recover both equations from the two boundary readings. -/
theorem weak_edge_forces (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (dd : am_mul Q e o d d z) (pr : am_star Q e o p r)
    (rx : am_mul Q e o r x u) (zx : am_mul Q e o z x a)
    (pj : am_mul Q e o p j b) (ax : Aligned Q e x) (ay : Aligned Q e y)
    (rh : Aligned Q e h) (rj : Aligned Q e j)
    (read : BoundaryRead Q e o (WeakEdge Q e o K L d p x y) h j) :
    IntrinsicSum Q u j y ∧ IntrinsicSum Q h a b := by
  have grp := an_group w
  obtain ⟨k,uk⟩ := grp.reversible.onto u y
  have rk := az_diff_axis w (am_closed w rx ax) ay uk
  obtain ⟨v,pk,_⟩ := am_total w (ad_axis w pj) k
  obtain ⟨l,al⟩ := grp.reversible.onto a v
  have rl := az_diff_axis w (am_closed w zx ax) (am_closed w pk rk) al
  have other := weak_edge_read w k' l' dd pr rx uk zx pk (an_swap w al)
  obtain ⟨lh,kj⟩ := boundary_unique w rl rk rh rj
    (weak_edge_tests w k' l' dd (ad_axis w pj) x y).2 other read
  exact ⟨(ag_rows w am_refl kj am_refl).mp uk,
    (ag_rows w lh am_refl (am_congr w pk pj am_refl kj)).mp (an_swap w al)⟩

#print axioms WeakEdge
#print axioms weak_edge_tests
#print axioms weak_edge_read
#print axioms weak_edge_boundary
#print axioms weak_edge_forces
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
